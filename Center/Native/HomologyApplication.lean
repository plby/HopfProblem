/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.PeriodConvention
import Center.Native.HomologyTopology
import Lib.Topology.Sheaves.Cohomology.TwoOpenParabolicData
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Restriction
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Trivialization
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.CyclicComponentSections
import Center.Native.TorusInvariants
import Center.Native.FinitePointSpecialization
import Center.Native.ForwardSections
import Center.Native.CuspFibre.NearbyUnit

/-!
# The native marking data of the homology receipts

The regular open `B° ⊆ B = ℍ/Γ ∪ {cusp}` of the native projection, its three punctures, the
marked base point and the marked traversal group, and the inverse images of open sets of the
base in the zero member `X₀`, as used by the Leray page of the projection `X₀ → B`
(textbook P018b).

The native finite-cover data of the parabolic vanishing criterion (textbook P018q): the coarse
coordinate `B° ≃ ℂ ∖ {0, 1}` transports the two vertical-slit pieces and their three overlap
strips; the cusp and the two cone points carry square charts (sup norm) with cofinal small discs,
and every small punctured disc is covered by two connected sectors lying in the two pieces, whose
overlap is two connected pieces in the strips of the ordered edges `(2,0), (0,1), (1,2)`.  At the
cone points the sectors are the radial slit discs; at the cusp they are the complements of the
lower, respectively upper, closed half-strips over `[0, 1]`.
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native

namespace Center.Native.Homology

/-- The marked base point `z ∈ ℍ°` of the regular locus, chosen from its nonemptiness. -/
def nativeMarkingBasepoint : regularLocus :=
  Classical.choice (show Nonempty regularLocus from ⟨Classical.choose PeriodConvention.native_surface_supplier.2.2.2.2.2.1, Classical.choose_spec PeriodConvention.native_surface_supplier.2.2.2.2.2.1⟩)

end Center.Native.Homology

namespace Center.Native.Homology

/-- The two cone points of the base lie in different `Γ`-orbits: the coarse coordinate takes
the values `0` and `1` at them. -/
theorem basePoint_zero_ne_one :
    FinitePoint.Charts.basePoint 0 ≠ FinitePoint.Charts.basePoint 1 := by
  intro h
  have h' : baseMk (FinitePoint.Charts.point 0) = baseMk (FinitePoint.Charts.point 1) :=
    OnePoint.coe_injective h
  have hc := congrArg Complex.constructedCoarseCoordinate h'
  rw [Complex.constructedCoarseCoordinate_mk, Complex.constructedCoarseCoordinate_mk] at hc
  have h0 : FinitePoint.Charts.point 0 = Complex.nativeFirstPoint :=
    UpperHalfPlane.ext (by rw [FinitePoint.Charts.point_values.1]; simp [Complex.nativeFirstPoint])
  have h1 : FinitePoint.Charts.point 1 = Complex.nativeSecondPoint :=
    UpperHalfPlane.ext (by rw [FinitePoint.Charts.point_values.2]; simp [Complex.nativeSecondPoint])
  rw [h0, h1, Complex.nativeCoarseCoordinate_values.1, Complex.nativeCoarseCoordinate_values.2]
    at hc
  exact zero_ne_one hc

/-- The cusp is not a point of the regular open. -/
theorem cuspPoint_notMem_regularOpen : cuspPoint ∉ regularOpen := by
  rw [mem_regularOpen_iff]
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty _ hz

/-- A cone point is not a point of the regular open. -/
theorem basePoint_notMem_regularOpen (i : Fin 2) :
    FinitePoint.Charts.basePoint i ∉ regularOpen := by
  rw [mem_regularOpen_iff]
  rintro ⟨z, hz, hzi⟩
  obtain ⟨g, hg⟩ := Quotient.exact (OnePoint.coe_injective hzi)
  have hg' : g • FinitePoint.Charts.point i = z := hg
  exact CharacterSection.smul_point_notMem_regularLocus i g (hg' ▸ hz)

set_option linter.unusedVariables false in
/-- The compactified base `B` is a two-sphere, its three exceptional points (the cusp and the two
cone points) are distinct, and they are exactly the points outside the regular open `B°`. -/
def nativePuncturedBaseData :
    {s : CompactBase ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
      Function.Injective (![cuspPoint, FinitePoint.Charts.basePoint 0,
        FinitePoint.Charts.basePoint 1] : Fin 3 → CompactBase) ∧
      ∀ y : CompactBase, y ∉ regularOpen ↔ ∃ i : Fin 3,
        y = (![cuspPoint, FinitePoint.Charts.basePoint 0,
          FinitePoint.Charts.basePoint 1] : Fin 3 → CompactBase) i} :=
  ⟨compactBaseHomeomorphSphere, by
    have hc : ∀ i : Fin 2, cuspPoint ≠ FinitePoint.Charts.basePoint i := fun i h =>
      OnePoint.coe_ne_infty _ h.symm
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact hc 0 h
    · exact hc 1 h
    · exact hc 0 h.symm
    · exact basePoint_zero_ne_one h
    · exact hc 1 h.symm
    · exact basePoint_zero_ne_one h.symm, by
    intro y
    constructor
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact ⟨0, rfl⟩
      | coe b =>
        induction b using Quotient.inductionOn with
        | h z =>
          have hz : z ∉ regularLocus := fun hz => hy (mem_regularOpen_iff.mpr ⟨z, hz, rfl⟩)
          obtain ⟨i, g, rfl⟩ := CharacterSection.exists_eq_smul_point_of_notMem_regularLocus hz
          have hb : ((Quotient.mk _ (g • FinitePoint.Charts.point i) : BaseOrbifold) :
              CompactBase) = FinitePoint.Charts.basePoint i := by
            show ((baseMk (g • FinitePoint.Charts.point i) : BaseOrbifold) : CompactBase) =
              (baseMk (FinitePoint.Charts.point i) : CompactBase)
            congr 1
            exact Quotient.sound ⟨g, rfl⟩
          rw [hb]
          fin_cases i
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact cuspPoint_notMem_regularOpen
      · exact basePoint_notMem_regularOpen 0
      · exact basePoint_notMem_regularOpen 1⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-- The inverse image `f⁻¹ V ⊆ X₀` of an open set `V` of the base. -/
def zeroInverseImageOpen (V : Opens CompactBaseCat) : Opens (ToricClosed 0) :=
  (Opens.map (toricCuspCap.projectionHom 0)).obj V

end Center.Native.Homology

namespace Center.Native.Homology

/-- The underlying set of `f⁻¹ V` is the preimage of `V`. -/
theorem zeroInverseImageOpen_coe (V : Opens CompactBaseCat) :
    (zeroInverseImageOpen V : Set (ToricClosed 0)) = toricProjection 0 ⁻¹' (V : Set CompactBaseCat) :=
  rfl

end Center.Native.Homology

namespace Center.Native.Homology

/-- For `W ⊆ V`, restricting `f` to `f⁻¹ W` and including into `V` agrees with including
`f⁻¹ W ⊆ f⁻¹ V` and restricting `f` there. -/
theorem zeroInverseImage_restriction_square
    (V W : Opens CompactBaseCat) (hWV : W ≤ V) :
    (fun a : zeroInverseImageOpen W =>
      (⟨toricProjection 0 (⟨a.val, hWV a.property⟩ : zeroInverseImageOpen V).val,
        (⟨a.val, hWV a.property⟩ : zeroInverseImageOpen V).property⟩ : V)) =
    (fun a : zeroInverseImageOpen W =>
      (⟨(⟨toricProjection 0 a.val, a.property⟩ : W).val,
        hWV (⟨toricProjection 0 a.val, a.property⟩ : W).property⟩ : V)) :=
  rfl

end Center.Native.Homology

namespace Center.Native.Homology

/-- The marking `m : F₂ ≃ π₁(B°, b)ᵒᵖ` of the traversal group of the regular base by positive
peripheral loops with endpoints `a₁`, `a₂`, `a₀`. -/
def nativeTraversalMarking : {mark : FreeGroup (Fin 2) ≃* RiemannSurface.TraversalGroup (regularMk nativeMarkingBasepoint) //
      PeriodConvention.regularEndpoint nativeMarkingBasepoint (mark (FreeGroup.of 0)) = a₁ ∧
      PeriodConvention.regularEndpoint nativeMarkingBasepoint (mark (FreeGroup.of 1)) = a₂ ∧
      PeriodConvention.regularEndpoint nativeMarkingBasepoint ((mark (FreeGroup.of 0) * mark (FreeGroup.of 1))⁻¹) = a₀ ∧
      RiemannSurface.IsPositiveMeridian (PeriodConvention.regularCoarseCoordinate (regularMk nativeMarkingBasepoint)) 0
        (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
          PeriodConvention.regularCoarseCoordinate.continuous⟩ (regularMk nativeMarkingBasepoint) (mark (FreeGroup.of 0))) ∧
      RiemannSurface.IsPositiveMeridian (PeriodConvention.regularCoarseCoordinate (regularMk nativeMarkingBasepoint)) 1
        (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
          PeriodConvention.regularCoarseCoordinate.continuous⟩ (regularMk nativeMarkingBasepoint) (mark (FreeGroup.of 1))) ∧
      RiemannSurface.IsPositiveInfinityMeridian (PeriodConvention.regularCoarseCoordinate (regularMk nativeMarkingBasepoint))
        (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
          PeriodConvention.regularCoarseCoordinate.continuous⟩ (regularMk nativeMarkingBasepoint)
          ((mark (FreeGroup.of 0) * mark (FreeGroup.of 1))⁻¹))} :=
  ⟨Classical.choose (PeriodConvention.marked_regular_meridians nativeMarkingBasepoint),
      Classical.choose_spec (PeriodConvention.marked_regular_meridians nativeMarkingBasepoint)⟩

end Center.Native.Homology

namespace Center.Native.Homology

/-- The endpoint homomorphism `e : F₂ → Γ` of the marked traversal group. -/
def nativeParabolicEndpoint : FreeGroup (Fin 2) →* Γ :=
  (PeriodConvention.regularEndpoint nativeMarkingBasepoint).comp nativeTraversalMarking.val.toMonoidHom

end Center.Native.Homology

namespace Center.Native.Homology

/-- The endpoint homomorphism `e : F₂ → Γ` is surjective: the regular locus is path connected. -/
theorem nativeParabolicEndpoint_surjective : Function.Surjective nativeParabolicEndpoint :=
  (RiemannSurface.endpoint_exact regularMk isQuotientCoveringMap_regularMk
    (regularMk nativeMarkingBasepoint) nativeMarkingBasepoint rfl).1.comp
    nativeTraversalMarking.val.surjective

end Center.Native.Homology

namespace Center.Native.Homology

/-- The universal cover `E` of the regular base, as the path cover at `b = [z]`. -/
abbrev NativeParabolicCover : Type :=
  PeriodConvention.UniversalRegular (regularMk nativeMarkingBasepoint)

/-- The deck action of `F₂` on `E`: prepending the marked loop `m(g)`. -/
@[instance_reducible]
def nativeParabolicDeckAction : MulAction (FreeGroup (Fin 2)) NativeParabolicCover :=
  { smul := fun g v => RiemannSurface.prepend (regularMk nativeMarkingBasepoint)
        (nativeTraversalMarking.val g) v
    one_smul := fun v => by
      obtain ⟨y, γ⟩ := v
      show (⟨y, (nativeTraversalMarking.val 1).unop.trans γ⟩ : NativeParabolicCover) = ⟨y, γ⟩
      rw [map_one]
      exact congrArg (Sigma.mk y) (Path.Homotopic.Quotient.refl_trans γ)
    mul_smul := fun g h v => by
      obtain ⟨y, γ⟩ := v
      show (⟨y, (nativeTraversalMarking.val (g * h)).unop.trans γ⟩ : NativeParabolicCover) =
        ⟨y, (nativeTraversalMarking.val g).unop.trans
          ((nativeTraversalMarking.val h).unop.trans γ)⟩
      rw [map_mul, RiemannSurface.traversal_mul]
      exact congrArg (Sigma.mk y) (Path.Homotopic.Quotient.trans_assoc _ _ _) }
attribute [local instance] nativeParabolicDeckAction

end Center.Native.Homology
attribute [local instance] Center.Native.Homology.nativeParabolicDeckAction

namespace Center.Native.Homology

/-- A quotient covering for a group action stays a quotient covering for an isomorphic group
acting through the isomorphism. -/
private theorem isQuotientCoveringMap_of_mulEquiv {E Y H K : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [Group H] [Group K] {f : E → Y} [MulAction K E]
    (hf : IsQuotientCoveringMap f K) (φ : H ≃* K) [MulAction H E]
    (hact : ∀ (h : H) (e : E), h • e = φ h • e) : IsQuotientCoveringMap f H where
  __ := hf.toIsQuotientMap
  continuous_const_smul h := by
    simpa only [hact] using hf.toContinuousConstSMul.continuous_const_smul (φ h)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [hf.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨φ.symm k, ?_⟩
      show φ.symm k • e₂ = e₁
      rw [hact, MulEquiv.apply_symm_apply]
      exact hk
    · rintro ⟨h, hh⟩
      refine ⟨φ h, ?_⟩
      show φ h • e₂ = e₁
      rw [← hact]
      exact hh
  disjoint e := by
    obtain ⟨U, hU, hU'⟩ := hf.disjoint e
    refine ⟨U, hU, fun h hne => φ.injective ?_⟩
    rw [map_one]
    apply hU'
    simpa only [hact] using hne

/-- The projection `p = h ∘ p₀ : E → B° ≅ U` of the universal cover to the regular open. -/
def nativeParabolicProjection : NativeParabolicCover → regularOpen :=
  regularBaseHomeo ∘ RiemannSurface.pathCoverProjection (regularMk nativeMarkingBasepoint)

attribute [local instance] RiemannSurface.prependAction in
/-- `p : E → U` is a principal `F₂`-cover for the marked deck action. -/
theorem nativeParabolicCovering :
    IsQuotientCoveringMap nativeParabolicProjection (FreeGroup (Fin 2)) := by
  let _ := PeriodConvention.regularBaseAtlas.charts
  have : ConnectedSpace regularBase :=
    isQuotientCoveringMap_regularMk.surjective.connectedSpace
      isQuotientCoveringMap_regularMk.continuous
  have h := RiemannSurface.isQuotientCoveringMap_pathCoverProjection
    (regularMk nativeMarkingBasepoint)
  exact (isQuotientCoveringMap_of_mulEquiv h nativeTraversalMarking.val
    (fun _ _ => rfl)).homeomorph_comp regularBaseHomeo

/-- The base lift `e₀ ∈ E`, the constant path class at `b`. -/
def nativeParabolicBasepoint : NativeParabolicCover :=
  RiemannSurface.pathCoverBase (regularMk nativeMarkingBasepoint)

end Center.Native.Homology

namespace Center.Native.Homology

/-- The based intermediate covering `q : E → ℍ°` is equivariant along `e : F₂ → Γ`. -/
theorem nativeIntermediate_equivariant
    (g : FreeGroup (Fin 2)) (v : NativeParabolicCover) :
    PeriodConvention.regularIntermediate nativeMarkingBasepoint (g • v) =
      nativeParabolicEndpoint g • PeriodConvention.regularIntermediate nativeMarkingBasepoint v :=
  RiemannSurface.intermediate_equivariance regularMk isQuotientCoveringMap_regularMk
    (regularMk nativeMarkingBasepoint) nativeMarkingBasepoint rfl
    (nativeTraversalMarking.val g) v

end Center.Native.Homology

namespace Center.Native.Homology

/-- The triangle `r ∘ q = p` over the regular open. -/
theorem nativeIntermediate_over :
    regularMkOpen ∘ PeriodConvention.regularIntermediate nativeMarkingBasepoint = nativeParabolicProjection := by
  rw [regularMkOpen_eq, Function.comp_assoc,
    (PeriodConvention.three_covers nativeMarkingBasepoint).2.2.2.2.2.2.1]
  rfl

end Center.Native.Homology

namespace Center.Native.Homology

/-- The base lift lies over the marked point `x = r(z)`. -/
theorem nativeParabolicBasepoint_eq :
    nativeParabolicProjection nativeParabolicBasepoint = regularMkOpen nativeMarkingBasepoint :=
  rfl

end Center.Native.Homology

namespace Center.Native.Homology

/-- The marking `π₁(U, x) ≃ F₂` of the fundamental group of the regular open: transport along
`h : B° ≃ U`, inversion into the opposite group and the inverse of `m`. -/
def nativeFundamentalMarking :
    FundamentalGroup regularOpen (regularMkOpen nativeMarkingBasepoint) ≃* FreeGroup (Fin 2) :=
  (FundamentalGroup.mulEquivOfHomeomorph regularBaseHomeo rfl).symm.trans
      ((MulEquiv.inv' (FundamentalGroup regularBase (regularMk nativeMarkingBasepoint))).trans
        nativeTraversalMarking.val.symm)

end Center.Native.Homology

namespace Center.Native.Homology

/-- The action of `F₂` on `Hⁿ⁺¹(T⁴; ℤ)` through `e : F₂ → Γ`. -/
@[instance_reducible]
def nativeParabolicCoefficientAction (n : ℕ) :
    DistribMulAction (FreeGroup (Fin 2)) (TorusCohomology (n + 1)) :=
  DistribMulAction.compHom (TorusCohomology (n + 1)) nativeParabolicEndpoint
attribute [local instance] nativeParabolicCoefficientAction

end Center.Native.Homology
attribute [local instance] Center.Native.Homology.nativeParabolicCoefficientAction

open TopCat.Sheaf.OpenRestriction
open Center.Native.Homology PeriodTorusHigherHomology
open TopCat.Sheaf.Parabolic SingularMayerVietoris
open scoped OnePoint

namespace Center.Native.Homology

/-! ### The native two-open and sector geometry (textbook P018q) -/

/-! ### Plane models of the puncture charts -/

/-- The real coordinates `(Im w, Re w)` of a complex number. -/
private def planeCoords : ℂ ≃ₜ (Fin 2 → ℝ) where
  toFun w := ![w.im, w.re]
  invFun x := (x 1 : ℂ) + (x 0 : ℂ) * Complex.I
  left_inv w := by apply Complex.ext <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_im
    · exact Complex.continuous_re
  continuous_invFun := by fun_prop

@[simp] private theorem planeCoords_zero (w : ℂ) : planeCoords w 0 = w.im := rfl
@[simp] private theorem planeCoords_one (w : ℂ) : planeCoords w 1 = w.re := rfl

private theorem planeCoords_norm_lt_iff (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖planeCoords w‖ < r ↔ |w.im| < r ∧ |w.re| < r := by
  rw [pi_norm_lt_iff hr]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- The radial homeomorphism of the open ball of radius `r` onto the plane,
`x ↦ (r - ‖x‖)⁻¹ x`. -/
private def ballHomeo (r : ℝ) (hr : 0 < r) : Metric.ball (0 : Fin 2 → ℝ) r ≃ₜ (Fin 2 → ℝ) where
  toFun x := (r - ‖(x : Fin 2 → ℝ)‖)⁻¹ • (x : Fin 2 → ℝ)
  invFun y := ⟨(r / (1 + ‖y‖)) • y, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    rw [mem_ball_zero_iff] at hx
    apply Subtype.ext
    have hpos : 0 < r - ‖x‖ := by linarith
    simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), smul_smul]
    have : r / (1 + (r - ‖x‖)⁻¹ * ‖x‖) * (r - ‖x‖)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  right_inv y := by
    simp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
    have : (r - r / (1 + ‖y‖) * ‖y‖)⁻¹ * (r / (1 + ‖y‖)) = 1 := by
      have h1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
      field_simp
      ring
    rw [this, one_smul]
  continuous_toFun := by
    refine Continuous.smul (f := fun x : Metric.ball (0 : Fin 2 → ℝ) r => (r - ‖(x : Fin 2 → ℝ)‖)⁻¹)
      (g := fun x : Metric.ball (0 : Fin 2 → ℝ) r => (x : Fin 2 → ℝ)) ?_ continuous_subtype_val
    refine Continuous.inv₀ (f := fun x : Metric.ball (0 : Fin 2 → ℝ) r => r - ‖(x : Fin 2 → ℝ)‖)
      (by fun_prop) ?_
    intro x
    have hx := x.2
    rw [mem_ball_zero_iff] at hx
    exact (sub_pos.mpr hx).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (f := fun y : Fin 2 → ℝ => r / (1 + ‖y‖)) ?_ continuous_id
    exact continuous_const.div (continuous_const.add continuous_norm) fun y => by positivity

private theorem ballHomeo_apply (r : ℝ) (hr : 0 < r) (x : Metric.ball (0 : Fin 2 → ℝ) r) :
    ballHomeo r hr x = (r - ‖(x : Fin 2 → ℝ)‖)⁻¹ • (x : Fin 2 → ℝ) := rfl

private theorem ballHomeo_scale_pos (r : ℝ) (_hr : 0 < r) (x : Metric.ball (0 : Fin 2 → ℝ) r) :
    0 < (r - ‖(x : Fin 2 → ℝ)‖)⁻¹ := by
  have hx := x.2
  rw [mem_ball_zero_iff] at hx
  exact inv_pos.mpr (by linarith)

private theorem ballHomeo_norm (r : ℝ) (hr : 0 < r) (x : Metric.ball (0 : Fin 2 → ℝ) r) :
    ‖ballHomeo r hr x‖ = ‖(x : Fin 2 → ℝ)‖ / (r - ‖(x : Fin 2 → ℝ)‖) := by
  rw [ballHomeo_apply, norm_smul, Real.norm_of_nonneg (ballHomeo_scale_pos r hr x).le,
    inv_mul_eq_div]

/-- The radial homeomorphism of the exterior `1 < ‖x‖` onto the punctured plane,
`x ↦ (‖x‖ (‖x‖ - 1))⁻¹ x`, with `‖x‖ ↦ 1 / (‖x‖ - 1)`. -/
private def exteriorHomeo : {x : Fin 2 → ℝ // 1 < ‖x‖} ≃ₜ {y : Fin 2 → ℝ // y ≠ 0} where
  toFun x := ⟨(‖(x : Fin 2 → ℝ)‖ * (‖(x : Fin 2 → ℝ)‖ - 1))⁻¹ • (x : Fin 2 → ℝ), by
    have hx := x.2
    have h0 : (x : Fin 2 → ℝ) ≠ 0 := fun h => by rw [h, norm_zero] at hx; linarith
    exact smul_ne_zero (inv_ne_zero (mul_ne_zero (by linarith) (by linarith))) h0⟩
  invFun y := ⟨((1 + ‖(y : Fin 2 → ℝ)‖) / ‖(y : Fin 2 → ℝ)‖ ^ 2) • (y : Fin 2 → ℝ), by
    have hy : 0 < ‖(y : Fin 2 → ℝ)‖ := norm_pos_iff.mpr y.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    have h1 : 0 < ‖x‖ - 1 := by linarith
    have h2 : 0 < ‖x‖ := by linarith
    simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), smul_smul]
    have : (1 + (‖x‖ * (‖x‖ - 1))⁻¹ * ‖x‖) / ((‖x‖ * (‖x‖ - 1))⁻¹ * ‖x‖) ^ 2 *
        (‖x‖ * (‖x‖ - 1))⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
    have : ((1 + ‖y‖) / ‖y‖ ^ 2 * ‖y‖ * ((1 + ‖y‖) / ‖y‖ ^ 2 * ‖y‖ - 1))⁻¹ *
        ((1 + ‖y‖) / ‖y‖ ^ 2) = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (f := fun x : {x : Fin 2 → ℝ // 1 < ‖x‖} =>
      (‖(x : Fin 2 → ℝ)‖ * (‖(x : Fin 2 → ℝ)‖ - 1))⁻¹)
      (g := fun x : {x : Fin 2 → ℝ // 1 < ‖x‖} => (x : Fin 2 → ℝ)) ?_ continuous_subtype_val
    refine Continuous.inv₀ (f := fun x : {x : Fin 2 → ℝ // 1 < ‖x‖} =>
      ‖(x : Fin 2 → ℝ)‖ * (‖(x : Fin 2 → ℝ)‖ - 1)) (by fun_prop) ?_
    intro x
    have hx := x.2
    exact mul_ne_zero (by linarith) (by linarith)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (f := fun y : {y : Fin 2 → ℝ // y ≠ 0} =>
      (1 + ‖(y : Fin 2 → ℝ)‖) / ‖(y : Fin 2 → ℝ)‖ ^ 2)
      (g := fun y : {y : Fin 2 → ℝ // y ≠ 0} => (y : Fin 2 → ℝ)) ?_ continuous_subtype_val
    refine Continuous.div (f := fun y : {y : Fin 2 → ℝ // y ≠ 0} => 1 + ‖(y : Fin 2 → ℝ)‖)
      (g := fun y : {y : Fin 2 → ℝ // y ≠ 0} => ‖(y : Fin 2 → ℝ)‖ ^ 2) (by fun_prop)
      (by fun_prop) ?_
    intro y
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr y.2)

private theorem exteriorHomeo_norm (x : {x : Fin 2 → ℝ // 1 < ‖x‖}) :
    ‖((exteriorHomeo x : {y : Fin 2 → ℝ // y ≠ 0}) : Fin 2 → ℝ)‖ =
      1 / (‖(x : Fin 2 → ℝ)‖ - 1) := by
  have hx := x.2
  change ‖(‖(x : Fin 2 → ℝ)‖ * (‖(x : Fin 2 → ℝ)‖ - 1))⁻¹ • (x : Fin 2 → ℝ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by
    exact mul_nonneg (by linarith) (by linarith)))]
  have h1 : 0 < ‖(x : Fin 2 → ℝ)‖ - 1 := by linarith
  have h2 : 0 < ‖(x : Fin 2 → ℝ)‖ := by linarith
  field_simp


private theorem planeCoords_norm_le (w : ℂ) : ‖planeCoords w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
  fin_cases i
  · simpa using Complex.abs_im_le_norm w
  · simpa using Complex.abs_re_le_norm w

/-- The translated coordinates `w ↦ (Im (w - c), Re (w - c))`. -/
private def centeredCoords (c : ℂ) : ℂ ≃ₜ (Fin 2 → ℝ) := (Homeomorph.subRight c).trans planeCoords

private theorem centeredCoords_apply (c w : ℂ) : centeredCoords c w = planeCoords (w - c) := rfl

/-- The open square `‖w - c‖_∞ < 1/2`. -/
private def coneSquare (c : ℂ) : Set ℂ := {w | ‖planeCoords (w - c)‖ < 1 / 2}

private theorem isOpen_coneSquare (c : ℂ) : IsOpen (coneSquare c) :=
  isOpen_lt (continuous_norm.comp (centeredCoords c).continuous) continuous_const

/-- The chart of the square `‖w - c‖_∞ < 1/2` onto the plane. -/
private def coneModelChart (c : ℂ) : coneSquare c ≃ₜ (Fin 2 → ℝ) :=
  ((centeredCoords c).subtype (q := fun x => x ∈ Metric.ball (0 : Fin 2 → ℝ) (1 / 2))
    (fun w => by rw [mem_ball_zero_iff]; rfl)).trans (ballHomeo (1 / 2) (by norm_num))

private theorem coneModelChart_apply (c : ℂ) (w : coneSquare c) :
    coneModelChart c w = (1 / 2 - ‖planeCoords ((w : ℂ) - c)‖)⁻¹ • planeCoords ((w : ℂ) - c) :=
  rfl

/-- The exterior `1 < ‖w - 1/2‖_∞` of the closed square around `[0, 1]`. -/
private def cuspExterior : Set ℂ := {w | 1 < ‖planeCoords (w - 1 / 2)‖}

private theorem isOpen_cuspExterior : IsOpen cuspExterior :=
  isOpen_lt continuous_const (continuous_norm.comp (centeredCoords (1 / 2)).continuous)

private theorem isCompact_compl_cuspExterior : IsCompact cuspExteriorᶜ := by
  have : cuspExteriorᶜ = centeredCoords (1 / 2) ⁻¹' Metric.closedBall 0 1 := by
    ext w
    simp [cuspExterior, centeredCoords_apply]
  rw [this]
  exact (centeredCoords (1 / 2)).isCompact_preimage.mpr (isCompact_closedBall 0 1)

/-- The punctured-disc model at infinity: `{∞} ∪ {1 < ‖w - 1/2‖_∞}`. -/
private def cuspModelDisc : Set (OnePoint ℂ) := insert ∞ ((↑) '' cuspExterior)

private theorem isOpen_cuspModelDisc : IsOpen cuspModelDisc := by
  rw [cuspModelDisc, OnePoint.isOpen_iff_of_mem (Set.mem_insert _ _)]
  have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' insert ∞ ((↑) '' cuspExterior) = cuspExterior := by
    ext w
    simp
  rw [hpre]
  exact ⟨isCompact_compl_cuspExterior.isClosed, isCompact_compl_cuspExterior⟩

/-- The value of the chart at infinity on a finite point. -/
private def cuspFinite (w : ℂ) : Fin 2 → ℝ :=
  (‖planeCoords (w - 1 / 2)‖ * (‖planeCoords (w - 1 / 2)‖ - 1))⁻¹ • planeCoords (w - 1 / 2)

/-- The chart at infinity as a function on the Riemann sphere. -/
private def cuspFun (y : OnePoint ℂ) : Fin 2 → ℝ := y.elim 0 cuspFinite

private theorem cuspFinite_norm (w : ℂ) (hw : w ∈ cuspExterior) :
    ‖cuspFinite w‖ = 1 / (‖planeCoords (w - 1 / 2)‖ - 1) :=
  exteriorHomeo_norm ⟨planeCoords (w - 1 / 2), hw⟩

private theorem cuspFinite_ne_zero (w : ℂ) (hw : w ∈ cuspExterior) : cuspFinite w ≠ 0 :=
  (exteriorHomeo ⟨planeCoords (w - 1 / 2), hw⟩).2

/-- The inverse of the chart at infinity on a nonzero vector. -/
private def cuspInvFinite (x : Fin 2 → ℝ) : ℂ :=
  planeCoords.symm (((1 + ‖x‖) / ‖x‖ ^ 2) • x) + 1 / 2

private theorem planeCoords_cuspInvFinite (x : Fin 2 → ℝ) :
    planeCoords (cuspInvFinite x - 1 / 2) = ((1 + ‖x‖) / ‖x‖ ^ 2) • x := by
  simp [cuspInvFinite]

private theorem cuspInvFinite_mem (x : Fin 2 → ℝ) (hx : x ≠ 0) : cuspInvFinite x ∈ cuspExterior := by
  have h := ((exteriorHomeo.symm ⟨x, hx⟩ : {x : Fin 2 → ℝ // 1 < ‖x‖})).2
  change 1 < ‖planeCoords (cuspInvFinite x - 1 / 2)‖
  rw [planeCoords_cuspInvFinite]
  exact h

private theorem cuspFinite_cuspInvFinite (x : Fin 2 → ℝ) (hx : x ≠ 0) : cuspFinite (cuspInvFinite x) = x := by
  have h := congrArg Subtype.val (exteriorHomeo.apply_symm_apply ⟨x, hx⟩)
  unfold cuspFinite
  rw [planeCoords_cuspInvFinite]
  exact h

private theorem cuspInvFinite_cuspFinite (w : ℂ) (hw : w ∈ cuspExterior) :
    cuspInvFinite (cuspFinite w) = w := by
  have h := congrArg Subtype.val (exteriorHomeo.symm_apply_apply ⟨planeCoords (w - 1 / 2), hw⟩)
  have h' : planeCoords.symm (((1 + ‖cuspFinite w‖) / ‖cuspFinite w‖ ^ 2) • cuspFinite w) =
      w - 1 / 2 := by
    rw [← planeCoords.symm_apply_apply (w - 1 / 2)]
    exact congrArg planeCoords.symm h
  rw [cuspInvFinite, h']
  ring

private theorem continuousAt_cuspFun_infty : ContinuousAt cuspFun ∞ := by
  rw [OnePoint.continuousAt_infty]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨centeredCoords (1 / 2) ⁻¹' Metric.closedBall 0 (1 + 1 / ε),
    Metric.isClosed_closedBall.preimage (centeredCoords (1 / 2)).continuous,
    (centeredCoords (1 / 2)).isCompact_preimage.mpr (isCompact_closedBall _ _), ?_⟩
  intro w hw
  simp only [Set.mem_compl_iff, Set.mem_preimage, mem_closedBall_zero_iff, not_le,
    centeredCoords_apply] at hw
  have hext : 1 < ‖planeCoords (w - 1 / 2)‖ := by
    have : 0 < 1 / ε := by positivity
    linarith
  apply hball
  change cuspFinite w ∈ Metric.ball (0 : Fin 2 → ℝ) ε
  rw [mem_ball_zero_iff]
  rw [cuspFinite_norm w hext, div_lt_iff₀ (by linarith)]
  have : 1 / ε * ε = 1 := by field_simp
  nlinarith

private theorem continuousAt_cuspFun_coe (w : ℂ) (hw : w ∈ cuspExterior) : ContinuousAt cuspFun w := by
  rw [OnePoint.continuousAt_coe]
  change ContinuousAt cuspFinite w
  have hw' : 1 < ‖planeCoords (w - 1 / 2)‖ := hw
  refine ContinuousAt.smul (f := fun w : ℂ =>
      (‖planeCoords (w - 1 / 2)‖ * (‖planeCoords (w - 1 / 2)‖ - 1))⁻¹)
    (g := fun w : ℂ => planeCoords (w - 1 / 2)) ?_ ((centeredCoords (1 / 2)).continuous.continuousAt)
  refine ContinuousAt.inv₀ ?_ ?_
  · exact ((continuous_norm.comp (centeredCoords (1 / 2)).continuous).mul
      ((continuous_norm.comp (centeredCoords (1 / 2)).continuous).sub continuous_const)).continuousAt
  · exact mul_ne_zero (by linarith) (by linarith)

/-- The inverse of the chart at infinity. -/
private def cuspInvFun (x : Fin 2 → ℝ) : OnePoint ℂ := if x = 0 then ∞ else (cuspInvFinite x : OnePoint ℂ)

private theorem cuspInvFun_mem (x : Fin 2 → ℝ) : cuspInvFun x ∈ cuspModelDisc := by
  unfold cuspInvFun
  split_ifs with hx
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, cuspInvFinite_mem x hx, rfl⟩

private theorem continuousAt_cuspInvFinite (x : Fin 2 → ℝ) (hx : x ≠ 0) : ContinuousAt cuspInvFinite x := by
  unfold cuspInvFinite
  refine ContinuousAt.add (planeCoords.symm.continuous.continuousAt.comp ?_) continuousAt_const
  refine ContinuousAt.smul (f := fun y : Fin 2 → ℝ => (1 + ‖y‖) / ‖y‖ ^ 2) ?_ continuousAt_id
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (continuous_const.add continuous_norm).continuousAt
  · exact (continuous_norm.pow 2).continuousAt
  · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)

private theorem continuous_cuspInvFun : Continuous cuspInvFun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : cuspInvFun 0 = ∞ := if_pos rfl
    rw [ContinuousAt, h0, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro t ⟨-, ht⟩
    obtain ⟨R, hR⟩ := ht.isBounded.subset_closedBall 0
    have hR' : 0 < max R 0 + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (inv_pos.mpr hR')] with y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [h0]
      exact Or.inr rfl
    · left
      refine ⟨cuspInvFinite y, fun hmem => ?_, (if_neg hy0).symm⟩
      have hb := hR hmem
      rw [mem_closedBall_zero_iff] at hb
      rw [mem_ball_zero_iff] at hy
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hn : ‖((1 + ‖y‖) / ‖y‖ ^ 2) • y‖ = (1 + ‖y‖) / ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      have hle : ‖((1 + ‖y‖) / ‖y‖ ^ 2) • y‖ ≤ ‖cuspInvFinite y‖ + 1 / 2 := by
        have h1 := planeCoords_norm_le (cuspInvFinite y - 1 / 2)
        have h2 : planeCoords (cuspInvFinite y - 1 / 2) = ((1 + ‖y‖) / ‖y‖ ^ 2) • y := by
          simp [cuspInvFinite]
        rw [h2] at h1
        refine h1.trans ?_
        have := norm_sub_le (cuspInvFinite y) (1 / 2 : ℂ)
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        linarith
      rw [hn] at hle
      have hy1 : ‖y‖ * (max R 0 + 1) < 1 := by
        have := mul_lt_mul_of_pos_right hy hR'
        rwa [inv_mul_cancel₀ hR'.ne'] at this
      have : (1 + ‖y‖) / ‖y‖ > max R 0 + 1 := by
        rw [gt_iff_lt, lt_div_iff₀ hpos]
        nlinarith
      have := le_max_left R 0
      linarith
  · have heq : cuspInvFun =ᶠ[nhds x] fun y => (cuspInvFinite y : OnePoint ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact if_neg hy
    rw [ContinuousAt, heq.eq_of_nhds]
    exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_cuspInvFinite x hx)).tendsto.congr'
      heq.symm

/-- The chart at infinity: `{∞} ∪ {1 < ‖w - 1/2‖_∞} ≃ₜ ℝ²`, with `∞ ↦ 0`. -/
private def cuspModelChart : cuspModelDisc ≃ₜ (Fin 2 → ℝ) where
  toFun y := cuspFun y.1
  invFun x := ⟨cuspInvFun x, cuspInvFun_mem x⟩
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    apply Subtype.ext
    induction y using OnePoint.rec with
    | infty => exact if_pos rfl
    | coe w =>
      have hw : w ∈ cuspExterior := by
        rcases hy with h | ⟨v, hv, hvw⟩
        · exact absurd h (OnePoint.coe_ne_infty w)
        · rw [← OnePoint.coe_injective hvw]; exact hv
      change cuspInvFun (cuspFinite w) = w
      rw [cuspInvFun, if_neg (cuspFinite_ne_zero w hw), cuspInvFinite_cuspFinite w hw]
  right_inv x := by
    by_cases hx : x = 0
    · subst hx
      change cuspFun (cuspInvFun 0) = 0
      rw [cuspInvFun, if_pos rfl]
      rfl
    · change cuspFun (cuspInvFun x) = x
      rw [cuspInvFun, if_neg hx]
      exact cuspFinite_cuspInvFinite x hx
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, hy⟩
    refine ContinuousAt.comp (g := cuspFun) ?_ continuous_subtype_val.continuousAt
    induction y using OnePoint.rec with
    | infty => exact continuousAt_cuspFun_infty
    | coe w =>
      have hw : w ∈ cuspExterior := by
        rcases hy with h | ⟨v, hv, hvw⟩
        · exact absurd h (OnePoint.coe_ne_infty w)
        · rw [← OnePoint.coe_injective hvw]; exact hv
      exact continuousAt_cuspFun_coe w hw
  continuous_invFun := continuous_cuspInvFun.subtype_mk _

private theorem cuspModelChart_infty : cuspModelChart ⟨∞, Set.mem_insert _ _⟩ = 0 := rfl

private theorem cuspModelChart_coe (w : ℂ) (hw : (w : OnePoint ℂ) ∈ cuspModelDisc) :
    cuspModelChart ⟨w, hw⟩ = cuspFinite w := rfl

/-- The coarse coordinate `B° ≃ ℂ ∖ {0, 1}` of the regular open. -/
def nativeFiniteCoordinate : regularOpen ≃ₜ TopCat.Sheaf.Parabolic.TwicePuncturedPlane :=
  regularBaseHomeo.symm.trans PeriodConvention.regularCoarseCoordinate

/-- The coarse coordinate of the compactified base, `B ≃ ℂ ∪ {∞}`. -/
private def compactCoordinate : CompactBase ≃ₜ OnePoint ℂ :=
  Complex.constructedCoarseCoordinate.onePointCongr

private theorem compactCoordinate_regular (u : regularOpen) :
    compactCoordinate u.val = (((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) : OnePoint ℂ) := by
  conv_lhs => rw [← regularBaseHomeo.apply_symm_apply u]
  rfl

private theorem compactCoordinate_cusp : compactCoordinate cuspPoint = ∞ := rfl

private theorem compactCoordinate_basePoint_zero :
    compactCoordinate (FinitePoint.Charts.basePoint 0) = ((0 : ℂ) : OnePoint ℂ) := by
  change ((Complex.constructedCoarseCoordinate (baseMk (FinitePoint.Charts.point 0)) : ℂ) :
    OnePoint ℂ) = _
  rw [Complex.constructedCoarseCoordinate_mk]
  have h0 : FinitePoint.Charts.point 0 = Complex.nativeFirstPoint :=
    UpperHalfPlane.ext (by rw [FinitePoint.Charts.point_values.1]; simp [Complex.nativeFirstPoint])
  rw [h0, Complex.nativeCoarseCoordinate_values.1]

private theorem compactCoordinate_basePoint_one :
    compactCoordinate (FinitePoint.Charts.basePoint 1) = ((1 : ℂ) : OnePoint ℂ) := by
  change ((Complex.constructedCoarseCoordinate (baseMk (FinitePoint.Charts.point 1)) : ℂ) :
    OnePoint ℂ) = _
  rw [Complex.constructedCoarseCoordinate_mk]
  have h1 : FinitePoint.Charts.point 1 = Complex.nativeSecondPoint :=
    UpperHalfPlane.ext (by rw [FinitePoint.Charts.point_values.2]; simp [Complex.nativeSecondPoint])
  rw [h1, Complex.nativeCoarseCoordinate_values.2]

/-! ### Opens of the regular open given by plane sets -/

/-- The open of `B°` whose coarse coordinate lies in an open set `A ⊆ ℂ`. -/
private def regularPlaneOpen (A : Set ℂ) (hA : IsOpen A) : Opens regularOpen :=
  ⟨{u | ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ A},
    hA.preimage (continuous_subtype_val.comp nativeFiniteCoordinate.continuous)⟩

private theorem mem_regularPlaneOpen (A : Set ℂ) (hA : IsOpen A) (u : regularOpen) :
    u ∈ regularPlaneOpen A hA ↔ ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ A :=
  Iff.rfl

private theorem regularPlaneOpen_mono {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (h : A ⊆ B) :
    regularPlaneOpen A hA ≤ regularPlaneOpen B hB := fun _ hu => h hu

/-- An open of `B°` given by a plane set avoiding `0, 1` is homeomorphic to that set. -/
private def regularPlaneOpenHomeo (A : Set ℂ) (hA : IsOpen A) (hA01 : ∀ w ∈ A, w ≠ 0 ∧ w ≠ 1) :
    regularPlaneOpen A hA ≃ₜ A where
  toFun u := ⟨((nativeFiniteCoordinate u.1 : TwicePuncturedPlane) : ℂ), u.2⟩
  invFun w := ⟨nativeFiniteCoordinate.symm ⟨w.1, hA01 w.1 w.2⟩, by
    change ((nativeFiniteCoordinate (nativeFiniteCoordinate.symm ⟨w.1, _⟩) :
      TwicePuncturedPlane) : ℂ) ∈ A
    rw [Homeomorph.apply_symm_apply]
    exact w.2⟩
  left_inv u := by
    apply Subtype.ext
    change nativeFiniteCoordinate.symm ⟨((nativeFiniteCoordinate u.1 : TwicePuncturedPlane) : ℂ), _⟩ = u.1
    rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    change ((nativeFiniteCoordinate (nativeFiniteCoordinate.symm ⟨w.1, _⟩) :
      TwicePuncturedPlane) : ℂ) = w.1
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := ((continuous_subtype_val.comp nativeFiniteCoordinate.continuous).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (nativeFiniteCoordinate.symm.continuous.comp
    ((continuous_subtype_val).subtype_mk _)).subtype_mk _

private theorem connectedSpace_regularPlaneOpen (A : Set ℂ) (hA : IsOpen A)
    (hA01 : ∀ w ∈ A, w ≠ 0 ∧ w ≠ 1) (hc : IsConnected A) :
    ConnectedSpace (regularPlaneOpen A hA) := by
  have : ConnectedSpace A := isConnected_iff_connectedSpace.mp hc
  exact (regularPlaneOpenHomeo A hA hA01).symm.surjective.connectedSpace
    (regularPlaneOpenHomeo A hA hA01).symm.continuous

/-! ### The slit pieces and their overlap strips in `B°` -/

/-- The continuous coarse coordinate as a morphism of spaces. -/
private abbrev nativeFiniteCoordinateHom : TopCat.of regularOpen ⟶ TopCat.of TwicePuncturedPlane :=
  TopCat.ofHom ⟨nativeFiniteCoordinate, nativeFiniteCoordinate.continuous⟩

/-- The open of `B°` over an open of `ℂ ∖ {0, 1}`. -/
private abbrev nativeOpen (V : Opens TwicePuncturedPlane) : Opens regularOpen :=
  (Opens.map nativeFiniteCoordinateHom).obj V

/-- The pullback open is homeomorphic to the open of `ℂ ∖ {0, 1}`. -/
private def nativeOpenHomeo (V : Opens TwicePuncturedPlane) : nativeOpen V ≃ₜ V :=
  nativeFiniteCoordinate.subtype (fun _ => Iff.rfl)

private theorem mem_nativeOpen (V : Opens TwicePuncturedPlane) (u : regularOpen) :
    u ∈ nativeOpen V ↔ nativeFiniteCoordinate u ∈ V := Iff.rfl

/-! ### The chart discs of the three punctures -/

/-- The chart at a finite puncture `c`, as a function on the plane. -/
private def coneFinite (c w : ℂ) : Fin 2 → ℝ :=
  (1 / 2 - ‖planeCoords (w - c)‖)⁻¹ • planeCoords (w - c)

private theorem coneModelChart_eq (c : ℂ) (w : coneSquare c) : coneModelChart c w = coneFinite c w := rfl

/-- The three plane discs: the exterior of the square around `[0, 1]` and the squares at `0, 1`. -/
private def planarDisc : Fin 3 → Set ℂ := ![cuspExterior, coneSquare 0, coneSquare 1]

/-- The three plane charts. -/
private def planarChart : Fin 3 → ℂ → (Fin 2 → ℝ) := ![cuspFinite, coneFinite 0, coneFinite 1]

/-- The three model discs in `ℂ ∪ {∞}`. -/
private def nativeDiscModel : Fin 3 → Set (OnePoint ℂ) :=
  ![cuspModelDisc, (↑) '' coneSquare 0, (↑) '' coneSquare 1]

private theorem isOpen_nativeDiscModel (i : Fin 3) : IsOpen (nativeDiscModel i) := by
  fin_cases i
  · exact isOpen_cuspModelDisc
  · exact OnePoint.isOpen_image_coe.mpr (isOpen_coneSquare 0)
  · exact OnePoint.isOpen_image_coe.mpr (isOpen_coneSquare 1)

/-- The model chart of a finite disc `(↑) '' S ≃ₜ S ≃ₜ ℝ²`. -/
private def coneDiscChart (c : ℂ) : ((↑) '' coneSquare c : Set (OnePoint ℂ)) ≃ₜ (Fin 2 → ℝ) :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (coneSquare c)).symm.trans
    (coneModelChart c)

private theorem coneDiscChart_coe (c w : ℂ) (hw : ((w : OnePoint ℂ)) ∈ ((↑) '' coneSquare c : Set (OnePoint ℂ)))
    (hw' : w ∈ coneSquare c) : coneDiscChart c ⟨w, hw⟩ = coneFinite c w := by
  have : (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (coneSquare c)).symm ⟨w, hw⟩ =
      ⟨w, hw'⟩ := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  change coneModelChart c ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    (coneSquare c)).symm ⟨w, hw⟩) = _
  rw [this]
  rfl

/-- The model charts of the three discs. -/
private def nativeModelChart : (i : Fin 3) → nativeDiscModel i ≃ₜ (Fin 2 → ℝ)
  | 0 => cuspModelChart
  | 1 => coneDiscChart 0
  | 2 => coneDiscChart 1

/-- The three chart discs in the compactified base. -/
private def nativeDisc (i : Fin 3) : Opens CompactBaseCat :=
  ⟨compactCoordinate ⁻¹' nativeDiscModel i,
    (isOpen_nativeDiscModel i).preimage compactCoordinate.continuous⟩

/-- The three charts. -/
private def nativeChart (i : Fin 3) : nativeDisc i ≃ₜ (Fin 2 → ℝ) :=
  (compactCoordinate.subtype (q := (· ∈ nativeDiscModel i)) (fun _ => Iff.rfl)).trans
    (nativeModelChart i)

/-- The cusp and the two cone points. -/
private def nativePoints : Fin 3 → CompactBase :=
  ![cuspPoint, FinitePoint.Charts.basePoint 0, FinitePoint.Charts.basePoint 1]

private theorem compactCoordinate_nativePoints (i : Fin 3) :
    compactCoordinate (nativePoints i) = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] i := by
  fin_cases i
  · exact compactCoordinate_cusp
  · exact compactCoordinate_basePoint_zero
  · exact compactCoordinate_basePoint_one

private theorem planeCoords_map_zero : planeCoords 0 = 0 := by
  funext i; fin_cases i <;> simp

private theorem coneSquare_self (c : ℂ) : c ∈ coneSquare c := by
  change ‖planeCoords (c - c)‖ < 1 / 2
  rw [sub_self, planeCoords_map_zero, norm_zero]
  norm_num

private theorem nativePoints_mem (i : Fin 3) : nativePoints i ∈ nativeDisc i := by
  change compactCoordinate (nativePoints i) ∈ nativeDiscModel i
  rw [compactCoordinate_nativePoints]
  fin_cases i
  · exact Set.mem_insert _ _
  · exact ⟨0, coneSquare_self 0, rfl⟩
  · exact ⟨1, coneSquare_self 1, rfl⟩

private theorem coneFinite_self (c : ℂ) : coneFinite c c = 0 := by
  simp [coneFinite, planeCoords_map_zero]

private theorem nativeChart_point (i : Fin 3) : nativeChart i ⟨nativePoints i, nativePoints_mem i⟩ = 0 := by
  fin_cases i
  · rfl
  · change coneDiscChart 0 ⟨compactCoordinate (nativePoints 1), _⟩ = 0
    have h : compactCoordinate (nativePoints 1) = ((0 : ℂ) : OnePoint ℂ) :=
      compactCoordinate_nativePoints 1
    simp only [h]
    rw [coneDiscChart_coe 0 0 _ (coneSquare_self 0), coneFinite_self]
  · change coneDiscChart 1 ⟨compactCoordinate (nativePoints 2), _⟩ = 0
    have h : compactCoordinate (nativePoints 2) = ((1 : ℂ) : OnePoint ℂ) :=
      compactCoordinate_nativePoints 2
    simp only [h]
    rw [coneDiscChart_coe 1 1 _ (coneSquare_self 1), coneFinite_self]

/-- A point of a square around `0` or `1` lies at real-part distance `< 1/2`. -/
private theorem coneSquare_iff (c w : ℂ) : w ∈ coneSquare c ↔ |w.im - c.im| < 1 / 2 ∧ |w.re - c.re| < 1 / 2 := by
  change ‖planeCoords (w - c)‖ < 1 / 2 ↔ _
  rw [planeCoords_norm_lt_iff _ (by norm_num)]
  simp

private theorem cuspExterior_iff (w : ℂ) :
    w ∈ cuspExterior ↔ 1 < |w.im| ∨ 1 < |w.re - 1 / 2| := by
  change 1 < ‖planeCoords (w - 1 / 2)‖ ↔ _
  rw [← not_le, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [Fin.forall_fin_two, planeCoords_zero, planeCoords_one, Complex.sub_im,
    Complex.sub_re, Real.norm_eq_abs, not_and_or, not_le]
  norm_num

private theorem nativeDiscModel_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint (nativeDiscModel i) (nativeDiscModel j)) := by
  have hcc : ∀ w : ℂ, w ∈ cuspExterior → w ∈ coneSquare 0 → False := fun w h1 h2 => by
    rw [cuspExterior_iff] at h1
    rw [coneSquare_iff] at h2
    simp only [Complex.zero_im, Complex.zero_re, sub_zero] at h2
    obtain ⟨h2i, h2r⟩ := h2
    rw [abs_lt] at h2r h2i
    rcases h1 with h | h
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2i.1, h2i.2]
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2r.1, h2r.2]
  have hc1 : ∀ w : ℂ, w ∈ cuspExterior → w ∈ coneSquare 1 → False := fun w h1 h2 => by
    rw [cuspExterior_iff] at h1
    rw [coneSquare_iff] at h2
    simp only [Complex.one_im, Complex.one_re, sub_zero] at h2
    obtain ⟨h2i, h2r⟩ := h2
    rw [abs_lt] at h2r h2i
    rcases h1 with h | h
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2i.1, h2i.2]
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2r.1, h2r.2]
  have h01 : ∀ w : ℂ, w ∈ coneSquare 0 → w ∈ coneSquare 1 → False := fun w h1 h2 => by
    rw [coneSquare_iff] at h1 h2
    simp only [Complex.zero_im, Complex.zero_re, Complex.one_im, Complex.one_re, sub_zero] at h1 h2
    have a := abs_lt.mp h1.2
    have b := abs_lt.mp h2.2
    linarith [a.2, b.1]
  have hinf : ∀ (c : ℂ) (y : OnePoint ℂ), y ∈ cuspModelDisc → y ∈ ((↑) '' coneSquare c : Set _) →
      ∃ w : ℂ, w ∈ cuspExterior ∧ w ∈ coneSquare c := by
    rintro c y (rfl | ⟨w, hw, rfl⟩) ⟨v, hv, hvy⟩
    · exact absurd hvy (OnePoint.coe_ne_infty v)
    · exact ⟨w, hw, OnePoint.coe_injective hvy ▸ hv⟩
  have hfin : ∀ (c d : ℂ) (y : OnePoint ℂ), y ∈ ((↑) '' coneSquare c : Set _) →
      y ∈ ((↑) '' coneSquare d : Set _) → ∃ w : ℂ, w ∈ coneSquare c ∧ w ∈ coneSquare d := by
    rintro c d y ⟨w, hw, rfl⟩ ⟨v, hv, hvy⟩
    exact ⟨w, hw, OnePoint.coe_injective hvy ▸ hv⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro y hi hj
  fin_cases i <;> fin_cases j <;> simp at hij
  · obtain ⟨w, h1, h2⟩ := hinf 0 y hi hj; exact hcc w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 1 y hi hj; exact hc1 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 0 y hj hi; exact hcc w h1 h2
  · obtain ⟨w, h1, h2⟩ := hfin 0 1 y hi hj; exact h01 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 1 y hj hi; exact hc1 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hfin 0 1 y hj hi; exact h01 w h1 h2

private theorem nativeDisc_disjoint : Pairwise (fun i j : Fin 3 => Disjoint (nativeDisc i) (nativeDisc j)) := by
  intro i j hij
  rw [disjoint_iff, ← SetLike.coe_set_eq]
  simp only [Opens.coe_inf, Opens.coe_bot]
  exact (Set.disjoint_iff_inter_eq_empty.mp ((nativeDiscModel_disjoint hij).preimage _))

/-! ### Regular points in the discs -/

private theorem mem_nativeDisc_regular (i : Fin 3) (u : regularOpen) :
    u.val ∈ nativeDisc i ↔ ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ planarDisc i := by
  change compactCoordinate u.val ∈ nativeDiscModel i ↔ _
  rw [compactCoordinate_regular]
  fin_cases i
  · change _ ∈ insert ∞ _ ↔ _
    simp [planarDisc]
  · simp [nativeDiscModel, planarDisc]
  · simp [nativeDiscModel, planarDisc]

private theorem nativeChart_regular (i : Fin 3) (u : regularOpen) (hu : u.val ∈ nativeDisc i) :
    nativeChart i ⟨u.val, hu⟩ = planarChart i ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) := by
  have hw := (mem_nativeDisc_regular i u).mp hu
  have hc := compactCoordinate_regular u
  fin_cases i
  · change cuspModelChart ⟨compactCoordinate u.val, hu⟩ = _
    simp only [hc]
    rfl
  · change coneDiscChart 0 ⟨compactCoordinate u.val, hu⟩ = _
    simp only [hc]
    exact coneDiscChart_coe 0 _ _ hw
  · change coneDiscChart 1 ⟨compactCoordinate u.val, hu⟩ = _
    simp only [hc]
    exact coneDiscChart_coe 1 _ _ hw

/-! ### The cofinal small discs -/

/-- The small disc `‖χᵢ‖ < 1/(n+1)` of the `i`-th chart. -/
private def nativeSmallDisc (i : Fin 3) (n : ℕ) : Opens CompactBaseCat :=
  ⟨Subtype.val '' (nativeChart i ⁻¹' Metric.ball 0 (1 / ((n : ℝ) + 1))),
    (nativeDisc i).isOpen.isOpenMap_subtype_val _
      (Metric.isOpen_ball.preimage (nativeChart i).continuous)⟩

private theorem mem_nativeSmallDisc (i : Fin 3) (n : ℕ) (x : nativeDisc i) :
    x.val ∈ nativeSmallDisc i n ↔ ‖nativeChart i x‖ < 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← Subtype.ext hyx]
    simpa [mem_ball_zero_iff] using hy
  · intro h
    exact ⟨x, by simpa [mem_ball_zero_iff] using h, rfl⟩

private theorem nativeSmallDisc_le (i : Fin 3) (n : ℕ) : nativeSmallDisc i n ≤ nativeDisc i := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

private theorem nativeSmallDisc_mem (i : Fin 3) (n : ℕ) : nativePoints i ∈ nativeSmallDisc i n := by
  refine (mem_nativeSmallDisc i n ⟨_, nativePoints_mem i⟩).mpr ?_
  rw [nativeChart_point, norm_zero]
  positivity

private theorem nativeSmallDisc_antitone (i : Fin 3) : Antitone (nativeSmallDisc i) := by
  intro n m hnm x hx
  have hxD := nativeSmallDisc_le i m hx
  have h := (mem_nativeSmallDisc i m ⟨x, hxD⟩).mp hx
  refine (mem_nativeSmallDisc i n ⟨x, hxD⟩).mpr (lt_of_lt_of_le h ?_)
  gcongr

private theorem nativeSmallDisc_cofinal (i : Fin 3) (V : Opens CompactBaseCat) (hV : nativePoints i ∈ V) :
    ∃ n, nativeSmallDisc i n ≤ V := by
  let W : Set (Fin 2 → ℝ) := (nativeChart i).symm ⁻¹' (Subtype.val ⁻¹' (V : Set CompactBase))
  have hW : IsOpen W := (V.isOpen.preimage continuous_subtype_val).preimage
    (nativeChart i).symm.continuous
  have h0 : (0 : Fin 2 → ℝ) ∈ W := by
    change ((nativeChart i).symm 0).val ∈ V
    rw [← nativeChart_point i, Homeomorph.symm_apply_apply]
    exact hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyW : nativeChart i y ∈ W := hball (Metric.ball_subset_ball hn.le hy)
  change ((nativeChart i).symm (nativeChart i y)).val ∈ V at hyW
  rwa [Homeomorph.symm_apply_apply] at hyW

private theorem mem_nativeSmallDisc_regular (i : Fin 3) (n : ℕ) (u : regularOpen) :
    u.val ∈ nativeSmallDisc i n ↔
      ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ planarDisc i ∧
        ‖planarChart i ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ)‖ < 1 / ((n : ℝ) + 1) := by
  constructor
  · intro h
    have hD := nativeSmallDisc_le i n h
    refine ⟨(mem_nativeDisc_regular i u).mp hD, ?_⟩
    rw [← nativeChart_regular i u hD]
    exact (mem_nativeSmallDisc i n ⟨_, hD⟩).mp h
  · rintro ⟨hD, h⟩
    have hD' := (mem_nativeDisc_regular i u).mpr hD
    refine (mem_nativeSmallDisc i n ⟨_, hD'⟩).mpr ?_
    rwa [nativeChart_regular i u hD']

/-! ### Sectors at the cone points -/

private theorem continuousOn_coneFinite (c : ℂ) : ContinuousOn (coneFinite c) (coneSquare c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (coneModelChart c).continuous

/-- The part of the square at `c` whose chart value lies in `T`. -/
private def coneSet (c : ℂ) (T : Set (Fin 2 → ℝ)) : Set ℂ := coneSquare c ∩ coneFinite c ⁻¹' T

private theorem isOpen_coneSet (c : ℂ) {T : Set (Fin 2 → ℝ)} (hT : IsOpen T) : IsOpen (coneSet c T) :=
  (continuousOn_coneFinite c).isOpen_inter_preimage (isOpen_coneSquare c) hT

/-- The chart identifies `coneSet c T` with `T`. -/
private def coneSetHomeo (c : ℂ) (T : Set (Fin 2 → ℝ)) : coneSet c T ≃ₜ T where
  toFun w := ⟨coneFinite c w, w.2.2⟩
  invFun x := ⟨((coneModelChart c).symm x : ℂ), ((coneModelChart c).symm x).2, by
    change coneFinite c _ ∈ T
    rw [← coneModelChart_eq, Homeomorph.apply_symm_apply]
    exact x.2⟩
  left_inv w := by
    apply Subtype.ext
    change (((coneModelChart c).symm (coneModelChart c ⟨w.1, w.2.1⟩)) : ℂ) = w.1
    rw [Homeomorph.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    show coneFinite c (((coneModelChart c).symm x.1 : coneSquare c) : ℂ) = x.1
    rw [← coneModelChart_eq, Homeomorph.apply_symm_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun w : coneSet c T => coneFinite c w) ?_ _
    exact (continuousOn_coneFinite c).comp_continuous continuous_subtype_val (fun w => w.2.1)
  continuous_invFun := by
    refine Continuous.subtype_mk (f := fun x : T => (((coneModelChart c).symm x.1 : coneSquare c) : ℂ))
      ?_ _
    exact continuous_subtype_val.comp ((coneModelChart c).symm.continuous.comp continuous_subtype_val)

private theorem isConnected_coneSet (c : ℂ) (T : Set (Fin 2 → ℝ)) [ConnectedSpace T] :
    IsConnected (coneSet c T) := by
  have : ConnectedSpace (coneSet c T) :=
    (coneSetHomeo c T).symm.surjective.connectedSpace (coneSetHomeo c T).symm.continuous
  exact isConnected_iff_connectedSpace.mpr this

/-- On the square the chart is a positive multiple of the centered coordinates. -/
private theorem coneFinite_eq (c w : ℂ) (hw : w ∈ coneSquare c) :
    ∃ t : ℝ, 0 < t ∧ coneFinite c w = t • planeCoords (w - c) :=
  ⟨_, ballHomeo_scale_pos (1 / 2) (by norm_num) ⟨planeCoords (w - c), by
    rw [mem_ball_zero_iff]; exact hw⟩, rfl⟩

private theorem coneFinite_zero_pos_iff (c w : ℂ) (hw : w ∈ coneSquare c) :
    0 < coneFinite c w 0 ↔ c.im < w.im := by
  obtain ⟨t, ht, he⟩ := coneFinite_eq c w hw
  rw [he, Pi.smul_apply, smul_eq_mul, planeCoords_zero, Complex.sub_im]
  constructor
  · intro h; nlinarith [(pos_iff_pos_of_mul_pos h).mp ht]
  · intro h; exact mul_pos ht (by linarith)

private theorem coneFinite_zero_neg_iff (c w : ℂ) (hw : w ∈ coneSquare c) :
    coneFinite c w 0 < 0 ↔ w.im < c.im := by
  obtain ⟨t, ht, he⟩ := coneFinite_eq c w hw
  rw [he, Pi.smul_apply, smul_eq_mul, planeCoords_zero, Complex.sub_im]
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  · intro h; exact mul_neg_of_pos_of_neg ht (by linarith)

private theorem coneFinite_one_neg_iff (c w : ℂ) (hw : w ∈ coneSquare c) :
    coneFinite c w 1 < 0 ↔ w.re < c.re := by
  obtain ⟨t, ht, he⟩ := coneFinite_eq c w hw
  rw [he, Pi.smul_apply, smul_eq_mul, planeCoords_one, Complex.sub_re]
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  · intro h; exact mul_neg_of_pos_of_neg ht (by linarith)

private theorem coneFinite_one_pos_iff (c w : ℂ) (hw : w ∈ coneSquare c) :
    0 < coneFinite c w 1 ↔ c.re < w.re := by
  obtain ⟨t, ht, he⟩ := coneFinite_eq c w hw
  rw [he, Pi.smul_apply, smul_eq_mul, planeCoords_one, Complex.sub_re]
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  · intro h; exact mul_pos ht (by linarith)

private theorem coneFinite_one_ne_iff (c w : ℂ) (hw : w ∈ coneSquare c) :
    coneFinite c w 1 ≠ 0 ↔ w.re ≠ c.re := by
  constructor
  · intro h he
    rcases lt_or_gt_of_ne h with h' | h'
    · exact absurd he ((coneFinite_one_neg_iff c w hw).mp h').ne
    · exact absurd he ((coneFinite_one_pos_iff c w hw).mp h').ne'
  · intro h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact ((coneFinite_one_neg_iff c w hw).mpr h').ne
    · exact ((coneFinite_one_pos_iff c w hw).mpr h').ne'

private theorem coneFinite_eq_zero_iff (c w : ℂ) (hw : w ∈ coneSquare c) : coneFinite c w = 0 ↔ w = c := by
  constructor
  · intro h
    have h' : coneModelChart c ⟨w, hw⟩ = coneModelChart c ⟨c, coneSquare_self c⟩ := by
      rw [coneModelChart_eq, coneModelChart_eq, h, coneFinite_self]
    exact congrArg Subtype.val ((coneModelChart c).injective h')
  · rintro rfl
    exact coneFinite_self w

/-- A point of the plane is `0` or `1`, or it lies in the twice-punctured plane. -/
private theorem coneSquare_ne (c w : ℂ) (hc : c = 0 ∨ c = 1) (hw : w ∈ coneSquare c) (hwc : w ≠ c) :
    w ≠ 0 ∧ w ≠ 1 := by
  rw [coneSquare_iff] at hw
  have hr := abs_lt.mp hw.2
  rcases hc with rfl | rfl
  · refine ⟨hwc, fun h => ?_⟩
    rw [h] at hr
    norm_num at hr
  · refine ⟨fun h => ?_, hwc⟩
    rw [h] at hr
    norm_num at hr

/-- The two sectors of the small punctured disc of radius `r` at `c`. -/
private def coneSector (c : ℂ) (r : ℝ) (s : Fin 2) : Set ℂ := coneSet c (radialSector r s)

/-- The two overlap pieces of the sectors at `c`. -/
private def coneOverlap (c : ℂ) (r : ℝ) (e : Fin 2) : Set ℂ := coneSet c (radialSectorOverlap r e)

private theorem coneSet_ne_zero (c : ℂ) (T : Set (Fin 2 → ℝ)) (hT : ∀ x ∈ T, x ≠ 0) (w : ℂ)
    (hw : w ∈ coneSet c T) : w ≠ c := fun h =>
  hT _ hw.2 ((coneFinite_eq_zero_iff c w hw.1).mpr h)

private theorem radialSector_ne_zero (r : ℝ) (s : Fin 2) (x : Fin 2 → ℝ) (hx : x ∈ radialSector r s) :
    x ≠ 0 := by
  fin_cases s
  · have h := (radialSector_cover r).subset (Or.inl hx)
    exact h.2
  · have h := (radialSector_cover r).subset (Or.inr hx)
    exact h.2

private theorem radialSectorOverlap_ne_zero (r : ℝ) (e : Fin 2) (x : Fin 2 → ℝ)
    (hx : x ∈ radialSectorOverlap r e) : x ≠ 0 := by
  have hcov : (radialSectorOverlap r e : Set (Fin 2 → ℝ)) ⊆ radialSector r 0 := by
    have := (radialSectorOverlap_cover r).le
    intro y hy
    have : y ∈ radialSectorOverlap r 0 ⊔ radialSectorOverlap r 1 := by
      fin_cases e
      · exact Or.inl hy
      · exact Or.inr hy
    exact ((radialSectorOverlap_cover r).le this).1
  exact radialSector_ne_zero r 0 x (hcov hx)

/-! ### Sectors at the cusp -/

private theorem lt_norm_planeCoords_iff (R : ℝ) (hR : 0 ≤ R) (w : ℂ) :
    R < ‖planeCoords (w - 1 / 2)‖ ↔ R < |w.im| ∨ R < |w.re - 1 / 2| := by
  rw [← not_le, pi_norm_le_iff_of_nonneg hR]
  simp only [Fin.forall_fin_two, planeCoords_zero, planeCoords_one, Complex.sub_im,
    Complex.sub_re, Real.norm_eq_abs, not_and_or, not_le]
  norm_num

/-- The radius function `‖w - 1/2‖_∞` at the cusp. -/
private abbrev cuspRadius (w : ℂ) : ℝ := ‖planeCoords (w - 1 / 2)‖

private theorem continuous_cuspRadius : Continuous cuspRadius :=
  continuous_norm.comp (centeredCoords (1 / 2)).continuous

/-- The two main sectors at the cusp outside the square of radius `R`: the complements of the
lower, respectively upper, closed half-strips over `[0, 1]`. -/
private def cuspSector (R : ℝ) : Fin 2 → Set ℂ :=
  ![{w | R < cuspRadius w ∧ (1 < w.re ∨ w.re < 0 ∨ 0 < w.im)},
    {w | R < cuspRadius w ∧ (1 < w.re ∨ w.re < 0 ∨ w.im < 0)}]

/-- The two overlap pieces at the cusp: to the right of `1` and to the left of `0`. -/
private def cuspOverlap (R : ℝ) : Fin 2 → Set ℂ :=
  ![{w | R < cuspRadius w ∧ 1 < w.re}, {w | R < cuspRadius w ∧ w.re < 0}]

private theorem isOpen_cuspSector (R : ℝ) (s : Fin 2) : IsOpen (cuspSector R s) := by
  have hR : IsOpen {w : ℂ | R < cuspRadius w} := isOpen_lt continuous_const continuous_cuspRadius
  have h1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  fin_cases s
  · exact hR.inter (h1.union (h2.union (isOpen_lt continuous_const Complex.continuous_im)))
  · exact hR.inter (h1.union (h2.union (isOpen_lt Complex.continuous_im continuous_const)))

private theorem isOpen_cuspOverlap (R : ℝ) (e : Fin 2) : IsOpen (cuspOverlap R e) := by
  have hR : IsOpen {w : ℂ | R < cuspRadius w} := isOpen_lt continuous_const continuous_cuspRadius
  fin_cases e
  · exact hR.inter (isOpen_lt continuous_const Complex.continuous_re)
  · exact hR.inter (isOpen_lt Complex.continuous_re continuous_const)

private theorem cuspRadius_ne (R : ℝ) (hR : 1 ≤ R) (w : ℂ) (hw : R < cuspRadius w) : w ≠ 0 ∧ w ≠ 1 := by
  constructor <;> rintro rfl <;> rw [lt_norm_planeCoords_iff R (by linarith)] at hw <;>
    norm_num at hw <;> rcases hw with h | h <;> linarith

private theorem cuspSector_ne (R : ℝ) (hR : 1 ≤ R) (s : Fin 2) (w : ℂ) (hw : w ∈ cuspSector R s) :
    w ≠ 0 ∧ w ≠ 1 := by
  fin_cases s <;> exact cuspRadius_ne R hR w hw.1

private theorem cuspOverlap_ne (R : ℝ) (hR : 1 ≤ R) (e : Fin 2) (w : ℂ) (hw : w ∈ cuspOverlap R e) :
    w ≠ 0 ∧ w ≠ 1 := by
  fin_cases e <;> exact cuspRadius_ne R hR w hw.1

private theorem cuspSector_mono {R S : ℝ} (h : R ≤ S) (s : Fin 2) : cuspSector S s ⊆ cuspSector R s := by
  fin_cases s <;> exact fun w hw => ⟨lt_of_le_of_lt h hw.1, hw.2⟩

private theorem cuspOverlap_mono {R S : ℝ} (h : R ≤ S) (e : Fin 2) : cuspOverlap S e ⊆ cuspOverlap R e := by
  fin_cases e <;> exact fun w hw => ⟨lt_of_le_of_lt h hw.1, hw.2⟩

private theorem cuspSector_cover (R : ℝ) (hR : 1 ≤ R) :
    cuspSector R 0 ∪ cuspSector R 1 = {w | R < cuspRadius w} := by
  ext w
  simp only [cuspSector, Set.mem_union, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases h1 : 1 < w.re
    · exact Or.inl ⟨h, Or.inl h1⟩
    by_cases h2 : w.re < 0
    · exact Or.inl ⟨h, Or.inr (Or.inl h2)⟩
    have hre : |w.re - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [not_lt.mp h1, not_lt.mp h2]
    have him : R < |w.im| := by
      rcases (lt_norm_planeCoords_iff R (by linarith) w).mp h with h' | h'
      · exact h'
      · linarith
    rcases lt_or_ge 0 w.im with h3 | h3
    · exact Or.inl ⟨h, Or.inr (Or.inr h3)⟩
    · refine Or.inr ⟨h, Or.inr (Or.inr ?_)⟩
      rw [abs_of_nonpos h3] at him
      linarith

private theorem cuspOverlap_cover (R : ℝ) :
    cuspOverlap R 0 ∪ cuspOverlap R 1 = cuspSector R 0 ∩ cuspSector R 1 := by
  ext w
  simp only [cuspSector, cuspOverlap, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
    · exact ⟨⟨h, Or.inl h1⟩, ⟨h, Or.inl h1⟩⟩
    · exact ⟨⟨h, Or.inr (Or.inl h1)⟩, ⟨h, Or.inr (Or.inl h1)⟩⟩
  · rintro ⟨⟨h, h0⟩, ⟨-, h1⟩⟩
    rcases h0 with h0 | h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h0⟩
    · rcases h1 with h1 | h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
      · linarith

private theorem cuspOverlap_disjoint (R : ℝ) : Disjoint (cuspOverlap R 0) (cuspOverlap R 1) := by
  rw [Set.disjoint_left]
  rintro w ⟨-, h0⟩ ⟨-, h1⟩
  change w.re < 0 at h1
  linarith

private theorem cuspOverlap_le_sector (R : ℝ) (e s : Fin 2) : cuspOverlap R e ⊆ cuspSector R s := by
  intro w hw
  have := (cuspOverlap_cover R).subset (show w ∈ cuspOverlap R 0 ∪ cuspOverlap R 1 by
    fin_cases e
    · exact Or.inl hw
    · exact Or.inr hw)
  fin_cases s
  · exact this.1
  · exact this.2

/-! ### Connectedness of the cusp sectors -/

private theorem isConnected_halfPlane_im_gt (R : ℝ) : IsConnected {w : ℂ | R < w.im} :=
  ⟨⟨(R + 1) * Complex.I, by simp⟩, (convex_halfSpace_gt Complex.imLm.isLinear R).isPreconnected⟩

private theorem isConnected_halfPlane_im_lt (R : ℝ) : IsConnected {w : ℂ | w.im < R} :=
  ⟨⟨(R - 1) * Complex.I, by simp⟩, (convex_halfSpace_lt Complex.imLm.isLinear R).isPreconnected⟩

private theorem isConnected_halfPlane_re_gt (R : ℝ) : IsConnected {w : ℂ | R < w.re} :=
  ⟨⟨((R + 1 : ℝ) : ℂ), by simp⟩, (convex_halfSpace_gt Complex.reLm.isLinear R).isPreconnected⟩

private theorem isConnected_halfPlane_re_lt (R : ℝ) : IsConnected {w : ℂ | w.re < R} :=
  ⟨⟨((R - 1 : ℝ) : ℂ), by simp⟩, (convex_halfSpace_lt Complex.reLm.isLinear R).isPreconnected⟩

private theorem isConnected_quadrant (A B : ℝ) (σ τ : Bool) :
    IsConnected {w : ℂ | (if σ then A < w.im else w.im < A) ∧ (if τ then B < w.re else w.re < B)} := by
  refine ⟨?_, ?_⟩
  · refine ⟨((if τ then B + 1 else B - 1 : ℝ) : ℂ) + ((if σ then A + 1 else A - 1 : ℝ) : ℂ) * Complex.I, ?_⟩
    cases σ <;> cases τ <;> simp
  · apply Convex.isPreconnected
    refine Convex.inter ?_ ?_
    · cases σ
      · exact convex_halfSpace_lt Complex.imLm.isLinear A
      · exact convex_halfSpace_gt Complex.imLm.isLinear A
    · cases τ
      · exact convex_halfSpace_lt Complex.reLm.isLinear B
      · exact convex_halfSpace_gt Complex.reLm.isLinear B


set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem isConnected_cuspSector (R : ℝ) (hR : 1 ≤ R) (s : Fin 2) : IsConnected (cuspSector R s) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hiff := lt_norm_planeCoords_iff R hR0
  fin_cases s
  · change IsConnected (cuspSector R 0)
    have e : cuspSector R 0 = (((({w : ℂ | R < w.im} ∪ {w | R + 1 / 2 < w.re}) ∪
        {w | w.re < 1 / 2 - R}) ∪
        {w : ℂ | (if false then -R < w.im else w.im < -R) ∧ (if true then 1 < w.re else w.re < 1)}) ∪
        {w : ℂ | (if false then -R < w.im else w.im < -R) ∧ (if false then 0 < w.re else w.re < 0)}) := by
      ext w
      simp only [cuspSector, Matrix.cons_val_zero, Set.mem_ofPred_eq, Set.mem_union, if_true,
        Bool.false_eq_true, if_false, cuspRadius, hiff]
      constructor
      · rintro ⟨h | h, h'⟩
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
          · rcases h' with h' | h' | h'
            · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
            · exact Or.inr ⟨by linarith, h'⟩
            · linarith
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by linarith))))
          · exact Or.inl (Or.inl (Or.inr (by linarith)))
      · rintro ((((h | h) | h) | ⟨h, h'⟩) | ⟨h, h'⟩)
        · exact ⟨Or.inl (lt_of_lt_of_le h (le_abs_self _)), Or.inr (Or.inr (by linarith))⟩
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (le_abs_self _)), Or.inl (by linarith)⟩
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (neg_le_abs _)), Or.inr (Or.inl (by linarith))⟩
        · exact ⟨Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _)), Or.inl h'⟩
        · exact ⟨Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _)), Or.inr (Or.inl h')⟩
    rw [e]
    refine IsConnected.union ⟨⟨-(R + 1), -(R + 1)⟩, Or.inl (Or.inr (by simp <;> linarith)),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    refine IsConnected.union ⟨⟨R + 1, -(R + 1)⟩, Or.inl (Or.inr (by simp <;> linarith)),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    refine IsConnected.union ⟨⟨-(R + 1), R + 1⟩, Or.inl (by simp),
      by simp <;> linarith⟩ ?_ (isConnected_halfPlane_re_lt _)
    exact IsConnected.union ⟨⟨R + 1, R + 1⟩, by simp, by simp <;> linarith⟩
      (isConnected_halfPlane_im_gt _) (isConnected_halfPlane_re_gt _)
  · change IsConnected (cuspSector R 1)
    have e : cuspSector R 1 = (((({w : ℂ | w.im < -R} ∪ {w | R + 1 / 2 < w.re}) ∪
        {w | w.re < 1 / 2 - R}) ∪
        {w : ℂ | (if true then R < w.im else w.im < R) ∧ (if true then 1 < w.re else w.re < 1)}) ∪
        {w : ℂ | (if true then R < w.im else w.im < R) ∧ (if false then 0 < w.re else w.re < 0)}) := by
      ext w
      simp only [cuspSector, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq,
        Set.mem_union, if_true, Bool.false_eq_true, if_false, cuspRadius, hiff]
      constructor
      · rintro ⟨h | h, h'⟩
        · rcases lt_abs.mp h with h | h
          · rcases h' with h' | h' | h'
            · exact Or.inl (Or.inr ⟨h, h'⟩)
            · exact Or.inr ⟨h, h'⟩
            · linarith
          · exact Or.inl (Or.inl (Or.inl (Or.inl (by linarith))))
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by linarith))))
          · exact Or.inl (Or.inl (Or.inr (by linarith)))
      · rintro ((((h | h) | h) | ⟨h, h'⟩) | ⟨h, h'⟩)
        · exact ⟨Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _)), Or.inr (Or.inr (by linarith))⟩
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (le_abs_self _)), Or.inl (by linarith)⟩
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (neg_le_abs _)), Or.inr (Or.inl (by linarith))⟩
        · exact ⟨Or.inl (lt_of_lt_of_le h (le_abs_self _)), Or.inl h'⟩
        · exact ⟨Or.inl (lt_of_lt_of_le h (le_abs_self _)), Or.inr (Or.inl h')⟩
    rw [e]
    refine IsConnected.union ⟨⟨-(R + 1), R + 1⟩, Or.inl (Or.inr (by simp <;> linarith)),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    refine IsConnected.union ⟨⟨R + 1, R + 1⟩, Or.inl (Or.inr (by simp <;> linarith)),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    refine IsConnected.union ⟨⟨-(R + 1), -(R + 1)⟩, Or.inl (by simp <;> linarith),
      by simp <;> linarith⟩ ?_ (isConnected_halfPlane_re_lt _)
    exact IsConnected.union ⟨⟨R + 1, -(R + 1)⟩, by simp <;> linarith, by simp <;> linarith⟩
      (isConnected_halfPlane_im_lt _) (isConnected_halfPlane_re_gt _)

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem isConnected_cuspOverlap (R : ℝ) (hR : 1 ≤ R) (e : Fin 2) : IsConnected (cuspOverlap R e) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hiff := lt_norm_planeCoords_iff R hR0
  fin_cases e
  · change IsConnected (cuspOverlap R 0)
    have e : cuspOverlap R 0 = ({w : ℂ | R + 1 / 2 < w.re} ∪
        {w : ℂ | (if true then R < w.im else w.im < R) ∧ (if true then 1 < w.re else w.re < 1)}) ∪
        {w : ℂ | (if false then -R < w.im else w.im < -R) ∧ (if true then 1 < w.re else w.re < 1)} := by
      ext w
      simp only [cuspOverlap, Matrix.cons_val_zero, Set.mem_ofPred_eq, Set.mem_union, if_true,
        Bool.false_eq_true, if_false, cuspRadius, hiff]
      constructor
      · rintro ⟨h | h, h'⟩
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · exact Or.inr ⟨by linarith, h'⟩
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inl (by linarith))
          · linarith
      · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (le_abs_self _)), by linarith⟩
        · exact ⟨Or.inl (lt_of_lt_of_le h (le_abs_self _)), h'⟩
        · exact ⟨Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _)), h'⟩
    rw [e]
    refine IsConnected.union ⟨⟨R + 1, -(R + 1)⟩, Or.inl (by simp <;> linarith),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    exact IsConnected.union ⟨⟨R + 1, R + 1⟩, by simp <;> linarith, by simp <;> (try constructor) <;> linarith⟩
      (isConnected_halfPlane_re_gt _) (isConnected_quadrant _ _ _ _)
  · change IsConnected (cuspOverlap R 1)
    have e : cuspOverlap R 1 = ({w : ℂ | w.re < 1 / 2 - R} ∪
        {w : ℂ | (if true then R < w.im else w.im < R) ∧ (if false then 0 < w.re else w.re < 0)}) ∪
        {w : ℂ | (if false then -R < w.im else w.im < -R) ∧ (if false then 0 < w.re else w.re < 0)} := by
      ext w
      simp only [cuspOverlap, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq,
        Set.mem_union, if_true, Bool.false_eq_true, if_false, cuspRadius, hiff]
      constructor
      · rintro ⟨h | h, h'⟩
        · rcases lt_abs.mp h with h | h
          · exact Or.inl (Or.inr ⟨h, h'⟩)
          · exact Or.inr ⟨by linarith, h'⟩
        · rcases lt_abs.mp h with h | h
          · linarith
          · exact Or.inl (Or.inl (by linarith))
      · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
        · exact ⟨Or.inr (lt_of_lt_of_le (by linarith) (neg_le_abs _)), by linarith⟩
        · exact ⟨Or.inl (lt_of_lt_of_le h (le_abs_self _)), h'⟩
        · exact ⟨Or.inl (lt_of_lt_of_le (by linarith) (neg_le_abs _)), h'⟩
    rw [e]
    refine IsConnected.union ⟨⟨-(R + 1), -(R + 1)⟩, Or.inl (by simp <;> linarith),
      by simp <;> (try constructor) <;> linarith⟩ ?_ (isConnected_quadrant _ _ _ _)
    exact IsConnected.union ⟨⟨-(R + 1), R + 1⟩, by simp <;> linarith, by simp <;> (try constructor) <;> linarith⟩
      (isConnected_halfPlane_re_lt _) (isConnected_quadrant _ _ _ _)

/-! ### The sectors of the three punctures in the plane -/

/-- The radius of the `n`-th small disc at the cusp: `‖w - 1/2‖_∞ > n + 2`. -/
private abbrev cuspRadiusBound (n : ℕ) : ℝ := (n : ℝ) + 2

/-- The two sectors of the `n`-th small punctured disc at the `i`-th puncture, in the plane. -/
private def planarSector : Fin 3 → ℕ → Fin 2 → Set ℂ
  | 0, n, s => cuspSector (cuspRadiusBound n) s
  | 1, n, s => coneSector 0 (1 / ((n : ℝ) + 1)) s
  | 2, n, s => coneSector 1 (1 / ((n : ℝ) + 1)) s

/-- The two overlap pieces of the sectors, in the plane. -/
private def planarSectorOverlap : Fin 3 → ℕ → Fin 2 → Set ℂ
  | 0, n, e => cuspOverlap (cuspRadiusBound n) e
  | 1, n, e => coneOverlap 0 (1 / ((n : ℝ) + 1)) e
  | 2, n, e => coneOverlap 1 (1 / ((n : ℝ) + 1)) e

private theorem isOpen_planarSector (i : Fin 3) (n : ℕ) (s : Fin 2) : IsOpen (planarSector i n s) := by
  fin_cases i
  · exact isOpen_cuspSector _ s
  · exact isOpen_coneSet 0 (radialSector _ s).isOpen
  · exact isOpen_coneSet 1 (radialSector _ s).isOpen

private theorem isOpen_planarSectorOverlap (i : Fin 3) (n : ℕ) (e : Fin 2) :
    IsOpen (planarSectorOverlap i n e) := by
  fin_cases i
  · exact isOpen_cuspOverlap _ e
  · exact isOpen_coneSet 0 (radialSectorOverlap _ e).isOpen
  · exact isOpen_coneSet 1 (radialSectorOverlap _ e).isOpen

private theorem one_le_cuspRadiusBound (n : ℕ) : 1 ≤ cuspRadiusBound n := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [cuspRadiusBound]
  linarith

private theorem planarSector_ne (i : Fin 3) (n : ℕ) (s : Fin 2) (w : ℂ) (hw : w ∈ planarSector i n s) :
    w ≠ 0 ∧ w ≠ 1 := by
  fin_cases i
  · exact cuspSector_ne _ (one_le_cuspRadiusBound n) s w hw
  · exact coneSquare_ne 0 w (Or.inl rfl) hw.1
      (coneSet_ne_zero 0 _ (radialSector_ne_zero _ s) w hw)
  · exact coneSquare_ne 1 w (Or.inr rfl) hw.1
      (coneSet_ne_zero 1 _ (radialSector_ne_zero _ s) w hw)

private theorem planarSectorOverlap_ne (i : Fin 3) (n : ℕ) (e : Fin 2) (w : ℂ)
    (hw : w ∈ planarSectorOverlap i n e) : w ≠ 0 ∧ w ≠ 1 := by
  fin_cases i
  · exact cuspOverlap_ne _ (one_le_cuspRadiusBound n) e w hw
  · exact coneSquare_ne 0 w (Or.inl rfl) hw.1
      (coneSet_ne_zero 0 _ (radialSectorOverlap_ne_zero _ e) w hw)
  · exact coneSquare_ne 1 w (Or.inr rfl) hw.1
      (coneSet_ne_zero 1 _ (radialSectorOverlap_ne_zero _ e) w hw)

private theorem isConnected_planarSector (i : Fin 3) (n : ℕ) (s : Fin 2) :
    IsConnected (planarSector i n s) := by
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  fin_cases i
  · exact isConnected_cuspSector _ (one_le_cuspRadiusBound n) s
  · have := radialSector_connected _ hr s
    exact isConnected_coneSet 0 _
  · have := radialSector_connected _ hr s
    exact isConnected_coneSet 1 _

private theorem isConnected_planarSectorOverlap (i : Fin 3) (n : ℕ) (e : Fin 2) :
    IsConnected (planarSectorOverlap i n e) := by
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  fin_cases i
  · exact isConnected_cuspOverlap _ (one_le_cuspRadiusBound n) e
  · have := radialSectorOverlap_connected _ hr e
    exact isConnected_coneSet 0 _
  · have := radialSectorOverlap_connected _ hr e
    exact isConnected_coneSet 1 _

private theorem coneSet_mono (c : ℂ) {T T' : Set (Fin 2 → ℝ)} (h : T ⊆ T') : coneSet c T ⊆ coneSet c T' :=
  fun _ hw => ⟨hw.1, h hw.2⟩

private theorem planarSector_antitone (i : Fin 3) (s : Fin 2) {n m : ℕ} (h : n ≤ m) :
    planarSector i m s ⊆ planarSector i n s := by
  have hr : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
  fin_cases i
  · exact cuspSector_mono (by simp only [cuspRadiusBound]; gcongr) s
  · exact coneSet_mono 0 (radialSector_mono hr s)
  · exact coneSet_mono 1 (radialSector_mono hr s)

private theorem planarSectorOverlap_antitone (i : Fin 3) (e : Fin 2) {n m : ℕ} (h : n ≤ m) :
    planarSectorOverlap i m e ⊆ planarSectorOverlap i n e := by
  have hr : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
  fin_cases i
  · exact cuspOverlap_mono (by simp only [cuspRadiusBound]; gcongr) e
  · exact coneSet_mono 0 (radialSectorOverlap_mono hr e)
  · exact coneSet_mono 1 (radialSectorOverlap_mono hr e)

private theorem coneSet_union (c : ℂ) (T T' : Set (Fin 2 → ℝ)) :
    coneSet c T ∪ coneSet c T' = coneSet c (T ∪ T') := by
  ext w
  simp only [coneSet, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
  tauto

private theorem coneSet_inter (c : ℂ) (T T' : Set (Fin 2 → ℝ)) :
    coneSet c T ∩ coneSet c T' = coneSet c (T ∩ T') := by
  ext w
  simp only [coneSet, Set.mem_inter_iff, Set.mem_preimage]
  tauto

private theorem planarSectorOverlap_cover (i : Fin 3) (n : ℕ) :
    planarSectorOverlap i n 0 ∪ planarSectorOverlap i n 1 =
      planarSector i n 0 ∩ planarSector i n 1 := by
  fin_cases i
  · exact cuspOverlap_cover _
  · change coneSet 0 _ ∪ coneSet 0 _ = coneSet 0 _ ∩ coneSet 0 _
    rw [coneSet_union, coneSet_inter]
    have := radialSectorOverlap_cover (1 / ((n : ℝ) + 1))
    rw [← SetLike.coe_set_eq, Opens.coe_sup, Opens.coe_inf] at this
    rw [this]
  · change coneSet 1 _ ∪ coneSet 1 _ = coneSet 1 _ ∩ coneSet 1 _
    rw [coneSet_union, coneSet_inter]
    have := radialSectorOverlap_cover (1 / ((n : ℝ) + 1))
    rw [← SetLike.coe_set_eq, Opens.coe_sup, Opens.coe_inf] at this
    rw [this]

private theorem planarSectorOverlap_disjoint (i : Fin 3) (n : ℕ) :
    Disjoint (planarSectorOverlap i n 0) (planarSectorOverlap i n 1) := by
  fin_cases i
  · exact cuspOverlap_disjoint _
  · rw [Set.disjoint_left]
    intro w h0 h1
    have := radialSectorOverlap_disjoint (1 / ((n : ℝ) + 1))
    rw [disjoint_iff, ← SetLike.coe_set_eq, Opens.coe_inf, Opens.coe_bot] at this
    exact (Set.eq_empty_iff_forall_notMem.mp this) _ ⟨h0.2, h1.2⟩
  · rw [Set.disjoint_left]
    intro w h0 h1
    have := radialSectorOverlap_disjoint (1 / ((n : ℝ) + 1))
    rw [disjoint_iff, ← SetLike.coe_set_eq, Opens.coe_inf, Opens.coe_bot] at this
    exact (Set.eq_empty_iff_forall_notMem.mp this) _ ⟨h0.2, h1.2⟩

private theorem planarSectorOverlap_le_sector (i : Fin 3) (n : ℕ) (e s : Fin 2) :
    planarSectorOverlap i n e ⊆ planarSector i n s := by
  intro w hw
  have h := (planarSectorOverlap_cover i n).subset (show w ∈ planarSectorOverlap i n 0 ∪
      planarSectorOverlap i n 1 by
    fin_cases e
    · exact Or.inl hw
    · exact Or.inr hw)
  fin_cases s
  · exact h.1
  · exact h.2

/-! ### Containment in the slit pieces and the overlap strips -/

/-- The plane set of the slit piece `s`. -/
private def slitSet (s : Fin 2) : Set ℂ :=
  if s = 0 then {w | 0 < w.im ∨ (w.re ≠ 0 ∧ w.re ≠ 1)} else {w | w.im < 0 ∨ (w.re ≠ 0 ∧ w.re ≠ 1)}

private theorem mem_slitPiece_iff (s : Fin 2) (z : TwicePuncturedPlane) :
    z ∈ slitPiece s ↔ z.val ∈ slitSet s := by
  fin_cases s <;> rfl

/-- The plane set of the overlap strip `k`. -/
private def stripSet' (k : Fin 3) : Set ℂ :=
  if k = 0 then {w | w.re < 0} else if k = 1 then {w | 0 < w.re ∧ w.re < 1} else {w | 1 < w.re}

private theorem mem_slitComponent_iff (k : Fin 3) (z : TwicePuncturedPlane) :
    z ∈ slitComponent k ↔ z.val ∈ stripSet' k := by
  fin_cases k <;> rfl

private theorem planarSector_le_slitSet (i : Fin 3) (n : ℕ) (s : Fin 2) :
    planarSector i n s ⊆ slitSet s := by
  intro w hw
  fin_cases i
  · fin_cases s
    · obtain ⟨-, h | h | h⟩ := hw
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl h
    · obtain ⟨-, h | h | h⟩ := hw
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl h
  all_goals
    obtain ⟨hsq, hx⟩ := hw
    have hre := abs_lt.mp ((coneSquare_iff _ w).mp hsq).2
    simp only [Complex.zero_re, Complex.one_re, sub_zero] at hre
  · fin_cases s
    · rcases hx.2 with h | h
      · exact Or.inl (by simpa using (coneFinite_zero_pos_iff 0 w hsq).mp h)
      · have h' := (coneFinite_one_ne_iff 0 w hsq).mp h
        simp only [Complex.zero_re] at h'
        exact Or.inr ⟨h', by linarith [hre.2]⟩
    · rcases hx.2 with h | h
      · exact Or.inl (by simpa using (coneFinite_zero_neg_iff 0 w hsq).mp h)
      · have h' := (coneFinite_one_ne_iff 0 w hsq).mp h
        simp only [Complex.zero_re] at h'
        exact Or.inr ⟨h', by linarith [hre.2]⟩
  · fin_cases s
    · rcases hx.2 with h | h
      · exact Or.inl (by simpa using (coneFinite_zero_pos_iff 1 w hsq).mp h)
      · have h' := (coneFinite_one_ne_iff 1 w hsq).mp h
        simp only [Complex.one_re] at h'
        exact Or.inr ⟨by linarith [hre.1], h'⟩
    · rcases hx.2 with h | h
      · exact Or.inl (by simpa using (coneFinite_zero_neg_iff 1 w hsq).mp h)
      · have h' := (coneFinite_one_ne_iff 1 w hsq).mp h
        simp only [Complex.one_re] at h'
        exact Or.inr ⟨by linarith [hre.1], h'⟩

private theorem planarSectorOverlap_le_strip (i : Fin 3) (n : ℕ) (e : Fin 2) :
    planarSectorOverlap i n e ⊆ stripSet' (peripheralEdge i e) := by
  intro w hw
  fin_cases i
  · fin_cases e
    · exact hw.2
    · exact hw.2
  all_goals
    obtain ⟨hsq, hx⟩ := hw
    have hre := abs_lt.mp ((coneSquare_iff _ w).mp hsq).2
    simp only [Complex.zero_re, Complex.one_re, sub_zero] at hre
  · fin_cases e
    · have h := (coneFinite_one_neg_iff 0 w hsq).mp hx.2
      simp only [Complex.zero_re] at h
      exact h
    · have h := (coneFinite_one_pos_iff 0 w hsq).mp hx.2
      simp only [Complex.zero_re] at h
      exact ⟨h, by linarith [hre.2]⟩
  · fin_cases e
    · have h := (coneFinite_one_neg_iff 1 w hsq).mp hx.2
      simp only [Complex.one_re] at h
      exact ⟨by linarith [hre.1], h⟩
    · have h := (coneFinite_one_pos_iff 1 w hsq).mp hx.2
      simp only [Complex.one_re] at h
      exact h

private theorem planarSector_cover (i : Fin 3) (n : ℕ) (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) :
    (w ∈ planarSector i n 0 ∨ w ∈ planarSector i n 1) ↔
      w ∈ planarDisc i ∧ ‖planarChart i w‖ < 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  fin_cases i
  · change w ∈ cuspSector _ 0 ∨ w ∈ cuspSector _ 1 ↔ w ∈ cuspExterior ∧ ‖cuspFinite w‖ < _
    rw [← Set.mem_union, cuspSector_cover _ (one_le_cuspRadiusBound n)]
    change cuspRadiusBound n < cuspRadius w ↔ _
    constructor
    · intro h
      have hext : 1 < cuspRadius w := lt_of_le_of_lt (one_le_cuspRadiusBound n) h
      refine ⟨hext, ?_⟩
      rw [cuspFinite_norm w hext, one_div_lt_one_div (by linarith) hn]
      simp only [cuspRadiusBound] at h
      linarith
    · rintro ⟨hext, h⟩
      rw [cuspFinite_norm w hext, one_div_lt_one_div (by change 1 < cuspRadius w at hext; linarith) hn]
        at h
      simp only [cuspRadiusBound]
      linarith
  all_goals
    rw [← Set.mem_union]
  · change w ∈ coneSet 0 _ ∪ coneSet 0 _ ↔ w ∈ coneSquare 0 ∧ ‖coneFinite 0 w‖ < _
    rw [coneSet_union, radialSector_cover]
    constructor
    · rintro ⟨hsq, h, -⟩
      exact ⟨hsq, h⟩
    · rintro ⟨hsq, h⟩
      exact ⟨hsq, h, fun h0 => hw.1 ((coneFinite_eq_zero_iff 0 w hsq).mp h0)⟩
  · change w ∈ coneSet 1 _ ∪ coneSet 1 _ ↔ w ∈ coneSquare 1 ∧ ‖coneFinite 1 w‖ < _
    rw [coneSet_union, radialSector_cover]
    constructor
    · rintro ⟨hsq, h, -⟩
      exact ⟨hsq, h⟩
    · rintro ⟨hsq, h⟩
      exact ⟨hsq, h, fun h0 => hw.2 ((coneFinite_eq_zero_iff 1 w hsq).mp h0)⟩

/-! ### The native two-open and sector geometry -/

/-- The slit pieces of `B°`. -/
private abbrev nativePiece (s : Fin 2) : Opens regularOpen := nativeOpen (slitPiece s)

/-- The overlap strips of `B°`. -/
private abbrev nativeOverlap (k : Fin 3) : Opens regularOpen := nativeOpen (slitComponent k)

/-- The open embedding of an open of `B°` given by a plane set into `ℂ`. -/
private theorem nativeOpen_isOpenEmbedding (V : Opens TwicePuncturedPlane) :
    Topology.IsOpenEmbedding (fun u : nativeOpen V => ((nativeFiniteCoordinate u.1 : TwicePuncturedPlane) : ℂ)) := by
  have h1 : Topology.IsOpenEmbedding (fun z : V => (z.1 : ℂ)) :=
    ((isOpen_ne.inter isOpen_ne : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1}).isOpenEmbedding_subtypeVal).comp
      V.isOpen.isOpenEmbedding_subtypeVal
  exact h1.comp (nativeOpenHomeo V).isOpenEmbedding

private theorem nativeOpen_locallyContractible (V : Opens TwicePuncturedPlane) :
    LocallyContractibleSpace (nativeOpen V) := by
  have : StronglyLocallyContractibleSpace ℂ := normedSpaceStronglyLocallyContractible ℂ
  have := (nativeOpen_isOpenEmbedding V).stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- The regular-open two-open and sector geometry of the native base. -/
def nativeTwoOpenParabolicGeometry : TopCat.Sheaf.Parabolic.TwoOpenParabolicGeometry regularOpen where
  piece := nativePiece
  cover := by
    ext u
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Opens.coe_top, Set.mem_univ, iff_true]
    have h := slitPiece_cover
    have hu : nativeFiniteCoordinate u ∈ (slitPiece 0 ⊔ slitPiece 1 : Opens _) := by
      rw [h]; trivial
    exact hu
  contractible s := by
    have := slitPiece_contractible s
    exact (nativeOpenHomeo (slitPiece s)).contractibleSpace_iff.mpr this
  locallyContractible s := nativeOpen_locallyContractible (slitPiece s)
  metrizable s := (nativeOpen_isOpenEmbedding (slitPiece s)).isEmbedding.metrizableSpace
  connected s := by
    have := slitPiece_contractible s
    have : ContractibleSpace (nativePiece s) :=
      (nativeOpenHomeo (slitPiece s)).contractibleSpace_iff.mpr this
    infer_instance
  overlap := nativeOverlap
  overlap_le k s := by
    have h : slitComponent k ≤ slitPiece s := by
      have hk : slitComponent k ≤ ⨆ k, slitComponent k := le_iSup _ k
      rw [slitComponent_cover] at hk
      exact hk.trans (by fin_cases s; exacts [inf_le_left, inf_le_right])
    exact fun u hu => h hu
  overlap_cover := by
    ext u
    simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, Opens.coe_inf, Set.mem_inter_iff]
    have h := congrArg (fun V : Opens TwicePuncturedPlane => nativeFiniteCoordinate u ∈ V)
      slitComponent_cover
    simp only [Opens.mem_iSup, Opens.mem_inf, eq_iff_iff] at h
    exact h
  overlap_disjoint k l hkl := by
    change Disjoint (nativeOverlap k) (nativeOverlap l)
    rw [disjoint_iff, ← SetLike.coe_set_eq]
    ext u
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hk hl
    have h : Disjoint (slitComponent k) (slitComponent l) := slitComponent_disjoint hkl
    rw [disjoint_iff] at h
    have : nativeFiniteCoordinate u ∈ (slitComponent k ⊓ slitComponent l : Opens _) := ⟨hk, hl⟩
    rw [h] at this
    exact this
  overlap_connected k := by
    have := slitComponent_connected k
    exact (nativeOpenHomeo (slitComponent k)).symm.surjective.connectedSpace
      (nativeOpenHomeo (slitComponent k)).symm.continuous
  points := nativePoints
  points_injective := nativePuncturedBaseData.2.1
  complement := nativePuncturedBaseData.2.2
  disc := nativeDisc
  point_mem := nativePoints_mem
  disc_disjoint := nativeDisc_disjoint
  chart := nativeChart
  chart_point := nativeChart_point
  smallDisc := nativeSmallDisc
  smallDisc_le := nativeSmallDisc_le
  smallDisc_mem := nativeSmallDisc_mem
  smallDisc_antitone := nativeSmallDisc_antitone
  smallDisc_chart := mem_nativeSmallDisc
  smallDisc_cofinal := nativeSmallDisc_cofinal
  sector i n s := regularPlaneOpen (planarSector i n s) (isOpen_planarSector i n s)
  sector_le_piece i n s u hu := (mem_slitPiece_iff s _).mpr (planarSector_le_slitSet i n s hu)
  sector_cover i n := by
    ext u
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe]
    change _ ∨ _ ↔ u.val ∈ nativeSmallDisc i n
    rw [mem_nativeSmallDisc_regular]
    exact planarSector_cover i n _ (nativeFiniteCoordinate u).2
  sector_connected i n s := connectedSpace_regularPlaneOpen _ _ (planarSector_ne i n s)
    (isConnected_planarSector i n s)
  sector_antitone i s _ _ h := regularPlaneOpen_mono _ _ (planarSector_antitone i s h)
  sectorOverlap i n e := regularPlaneOpen (planarSectorOverlap i n e) (isOpen_planarSectorOverlap i n e)
  sectorOverlap_le_sector i n e s := regularPlaneOpen_mono _ _ (planarSectorOverlap_le_sector i n e s)
  sectorOverlap_le_overlap i n e u hu :=
    (mem_slitComponent_iff _ _).mpr (planarSectorOverlap_le_strip i n e hu)
  sectorOverlap_cover i n := by
    ext u
    simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe]
    have h := congrArg (fun A : Set ℂ => ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ A)
      (planarSectorOverlap_cover i n)
    simp only [Set.mem_union, Set.mem_inter_iff, eq_iff_iff] at h
    exact h
  sectorOverlap_disjoint i n := by
    rw [disjoint_iff, ← SetLike.coe_set_eq]
    ext u
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h0 h1 => Set.disjoint_left.mp (planarSectorOverlap_disjoint i n) h0 h1
  sectorOverlap_connected i n e := connectedSpace_regularPlaneOpen _ _ (planarSectorOverlap_ne i n e)
    (isConnected_planarSectorOverlap i n e)
  sectorOverlap_antitone i e _ _ h := regularPlaneOpen_mono _ _ (planarSectorOverlap_antitone i e h)

theorem nativeTwoOpenParabolicGeometry_piece (s : Fin 2) :
    nativeTwoOpenParabolicGeometry.piece s =
      (Opens.map (TopCat.ofHom ⟨nativeFiniteCoordinate, nativeFiniteCoordinate.continuous⟩)).obj
        (TopCat.Sheaf.Parabolic.slitPiece s) :=
  rfl

theorem nativeTwoOpenParabolicGeometry_points :
    nativeTwoOpenParabolicGeometry.points = ![cuspPoint, FinitePoint.Charts.basePoint 0, FinitePoint.Charts.basePoint 1] :=
  rfl

/-! ### Two-open coefficients from sections of a principal cover -/

section CoverCoefficients

open PrincipalCoverLocalSystem

variable {G E X M : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [AddCommGroup M] [DistribMulAction G M]

/-- The value at a section point of the restricted constant section of value `m`. -/
private theorem constantRestriction_value (p : E → X) (hp : IsQuotientCoveringMap p G) (U : Opens X)
    (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (m : M) (x : U) :
    ((restrictionGlobalEquiv U (sheaf (M := M) p hp)
      ((constantSheafRestrictionIsoOfSection (M := M) p hp U s hs).hom.hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m))).1
        ⟨s x, by rw [hs]; exact x.2⟩) = m := by
  let c := (constantSheafRestrictionIsoOfSection (M := M) p hp U s hs).hom.hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m)
  have h1 : ((restrictionGlobalEquiv U (sheaf (M := M) p hp) c).1 ⟨s x, by rw [hs]; exact x.2⟩) =
      ((show equivariantSections (M := M) p hp ((openImage (X := TopCat.of X) U).obj ⊤) from c).1
        ⟨s x, by
          change p (s x) ∈ (openImage (X := TopCat.of X) U).obj ⊤
          rw [openImage_top, hs]; exact x.2⟩) := rfl
  let _ := restrictedMulAction p hp U
  let hpU := restrictedProjection_isQuotientCoveringMap p hp U
  let c₀ := (constantSheafIsoOfSection (M := M) (restrictedProjection p U) hpU
      (restrictedCoverSection p U s hs)
      (restrictedProjection_restrictedCoverSection p U s hs)).hom.hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m)
  have h2 : ((show equivariantSections (M := M) p hp ((openImage (X := TopCat.of X) U).obj ⊤)
        from c).1 ⟨s x, by
          change p (s x) ∈ (openImage (X := TopCat.of X) U).obj ⊤
          rw [openImage_top, hs]; exact x.2⟩) =
      ((show equivariantSections (M := M) (restrictedProjection p U) hpU ⊤ from c₀).1
        ⟨restrictedCoverSection p U s hs x, trivial⟩) := rfl
  have h3a : ((show equivariantSections (M := M) (restrictedProjection p U) hpU ⊤ from c₀).1
        ⟨restrictedCoverSection p U s hs x, trivial⟩) =
      (constantComparisonData (M := M) (restrictedProjection p U) hpU
        (restrictedCoverSection p U s hs)
        (restrictedProjection_restrictedCoverSection p U s hs)).stalkMap
          (restrictedCoverSection p U s hs x)
        ((TopCat.ConstantSheaf.sheaf (TopCat.of U) (AddCommGrpCat.of M)).presheaf.germ ⊤ _ trivial
          ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m)) := rfl
  have h3b : ((TopCat.ConstantSheaf.stalkIso (TopCat.of U) (AddCommGrpCat.of M)
      (restrictedProjection p U (restrictedCoverSection p U s hs x))).hom
        ((TopCat.ConstantSheaf.sheaf (TopCat.of U) (AddCommGrpCat.of M)).presheaf.germ ⊤ _ trivial
          ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m))) = m :=
    ConcreteCategory.congr_hom (TopCat.ConstantSheaf.unit_germ_stalkIso_hom (TopCat.of U)
      (AddCommGrpCat.of M) (restrictedProjection p U (restrictedCoverSection p U s hs x)) ⊤ trivial) m
  have h3c : sectionCoordinate (restrictedProjection p U) hpU (restrictedCoverSection p U s hs)
      (restrictedProjection_restrictedCoverSection p U s hs)
      (restrictedCoverSection p U s hs x) = 1 := by
    unfold sectionCoordinate
    rw [IsQuotientCoveringMap.fiberEquivGroup_eq_iff, one_smul]
    simp [restrictedProjection_restrictedCoverSection]
  rw [h1, h2, h3a]
  exact (congrArg₂ (fun (g : G) (v : M) => g • v) h3c h3b).trans (one_smul G m)

/-- The trivialization of a sheaf isomorphic to a principal-cover local system along a section
over an open. -/
private def sectionTrivialization (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp) (U : Opens X)
    (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) :
    (restriction U).obj F ≅ TopCat.ConstantSheaf.sheaf (TopCat.of U) (AddCommGrpCat.of M) :=
  (restriction U).mapIso φ ≪≫ (constantSheafRestrictionIsoOfSection (M := M) p hp U s hs).symm

/-- A section of `F` read as an equivariant function on the total space of the cover. -/
private def coverSection (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp) (V : Opens X) :
    Sections F V →+ equivariantSections (M := M) p hp V :=
  ConcreteCategory.hom (φ.hom.hom.app (op V))

private theorem coverSection_constant (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp) (U : Opens X)
    (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (m : M) (x : U) :
    (coverSection p hp F φ U (constantSection (L := F) U (sectionTrivialization p hp F φ U s hs) m)).1
      ⟨s x, by rw [hs]; exact x.2⟩ = m := by
  unfold coverSection constantSection
  erw [← restrictionGlobalEquiv_naturality]
  have key : ((restriction U).map φ.hom).hom.app (op ⊤)
      ((sectionTrivialization p hp F φ U s hs).inv.hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m)) =
      (constantSheafRestrictionIsoOfSection (M := M) p hp U s hs).hom.hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of M)).app (op ⊤) m) := by
    have hc : (sectionTrivialization p hp F φ U s hs).inv ≫ (restriction U).map φ.hom =
        (constantSheafRestrictionIsoOfSection (M := M) p hp U s hs).hom := by
      simp [sectionTrivialization]
    rw [← hc]
    rfl
  rw [key]
  exact constantRestriction_value p hp U s hs m x

private theorem coverSection_restrict (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp)
    {V W : Opens X} (h : W ≤ V) (t : Sections F V) (e : LiftedOpen p W) :
    (coverSection p hp F φ W (sectionRestrict F h t)).1 e =
      (coverSection p hp F φ V t).1 ⟨e.1, h e.2⟩ := by
  have := ConcreteCategory.congr_hom (φ.hom.hom.naturality (homOfLE h).op) t
  unfold coverSection sectionRestrict
  erw [← ConcreteCategory.comp_apply, this]
  rfl

private theorem coverSection_injective (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp) (V : Opens X) :
    Function.Injective (coverSection p hp F φ V) := by
  intro a b hab
  have h := congrArg (φ.inv.hom.app (op V)).hom hab
  have hinv : ∀ t, (φ.inv.hom.app (op V)).hom (coverSection p hp F φ V t) = t := fun t => by
    change ((φ.hom ≫ φ.inv).hom.app (op V)).hom t = t
    rw [φ.hom_inv_id]
    rfl
  rwa [hinv, hinv] at h

/-- The point of the lifted open `p⁻¹ V` given by a section over a larger open. -/
private def sectionPoint (p : E → X) {U V : Opens X} (s : C(U, E)) (hs : ∀ x, p (s x) = x.1)
    (hV : V ≤ U) (x : V) : LiftedOpen p V :=
  ⟨s ⟨x.1, hV x.2⟩, by rw [hs]; exact x.2⟩

private theorem continuous_sectionPoint (p : E → X) {U V : Opens X} (s : C(U, E))
    (hs : ∀ x, p (s x) = x.1) (hV : V ≤ U) : Continuous (sectionPoint p s hs hV) :=
  (s.continuous.comp (continuous_inclusion hV)).subtype_mk _

/-- On a connected open below the domain of a section, an equivariant locally constant function
takes the same value at all section points. -/
private theorem sectionPoint_const (p : E → X) (hp : IsQuotientCoveringMap p G) {U V : Opens X}
    (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (hV : V ≤ U) [ConnectedSpace V]
    (f : equivariantSections (M := M) p hp V) (x y : V) :
    f.1 (sectionPoint p s hs hV x) = f.1 (sectionPoint p s hs hV y) :=
  (f.1.isLocallyConstant.comp_continuous (continuous_sectionPoint p s hs hV)).apply_eq_of_preconnectedSpace
    x y

/-- An equivariant function vanishing at one section point of a connected open vanishes. -/
private theorem eq_zero_of_sectionPoint (p : E → X) (hp : IsQuotientCoveringMap p G)
    {U V : Opens X} (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (hV : V ≤ U) [ConnectedSpace V]
    (f : equivariantSections (M := M) p hp V) (x : V) (hf : f.1 (sectionPoint p s hs hV x) = 0) :
    f = 0 := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro e
  let y : V := ⟨p e.1, e.2⟩
  obtain ⟨g, hg⟩ : e.1 ∈ MulAction.orbit G (sectionPoint p s hs hV y).1 :=
    hp.apply_eq_iff_mem_orbit.mp (by simp [sectionPoint, hs, y])
  have he : e = liftedAction p hp V g (sectionPoint p s hs hV y) := Subtype.ext hg.symm
  rw [he, f.2 g, sectionPoint_const p hp s hs hV f y x, hf, smul_zero]
  rfl

/-- The coordinate of a section over a connected open below a piece: its value at a section
point. -/
private def sectionValueHom (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp)
    {U V : Opens X} (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (hV : V ≤ U) (x : V) :
    Sections F V →+ M where
  toFun t := (coverSection p hp F φ V t).1 (sectionPoint p s hs hV x)
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

private theorem sectionValueHom_bijective (p : E → X) (hp : IsQuotientCoveringMap p G)
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) (φ : F ≅ sheaf (M := M) p hp)
    {U V : Opens X} (s : C(U, E)) (hs : ∀ x, p (s x) = x.1) (hV : V ≤ U) [ConnectedSpace V]
    (x : V) : Function.Bijective (sectionValueHom p hp F φ s hs hV x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    apply coverSection_injective p hp F φ V
    rw [map_zero]
    exact eq_zero_of_sectionPoint p hp s hs hV _ x ht
  · intro m
    refine ⟨sectionRestrict F hV (constantSection (L := F) U (sectionTrivialization p hp F φ U s hs) m), ?_⟩
    change (coverSection p hp F φ V _).1 _ = m
    rw [coverSection_restrict]
    exact coverSection_constant p hp F φ U s hs m ⟨x.1, hV x.2⟩

/-- Two-open coefficient data from a principal cover: given a sheaf isomorphic to the local
system of a principal `G`-cover, continuous sections of the cover over the two pieces and elements
`t₀, t₁, t₂ ∈ G` with `σ₀ = tₖ σ₁` on the `k`-th overlap component, whose actions are the three
transitions of `ρ`, the trivializations along the sections and the values at section points form
two-open parabolic coefficient data. -/
private def coverCoefficients {Y : TopCat.{0}} (U : Opens Y) {E' : Type} [TopologicalSpace E']
    [MulAction G E'] (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (Gm : TwoOpenParabolicGeometry U) (p : E' → U) (hp : IsQuotientCoveringMap p G)
    (φ : L ≅ sheaf (M := M) p hp) (σ : ∀ s, C(Gm.piece s, E')) (hσ : ∀ s x, p (σ s x) = x.1)
    (t : Fin 3 → G)
    (ht : ∀ k (x : U) (hx : x ∈ Gm.overlap k),
      σ 0 ⟨x, Gm.overlap_le k 0 hx⟩ = t k • σ 1 ⟨x, Gm.overlap_le k 1 hx⟩)
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (hρ : ∀ k m, transition ρ k m = t k • m) :
    TwoOpenParabolicCoefficients U L ρ Gm where
  trivialization s := sectionTrivialization p hp L φ (Gm.piece s) (σ s) (hσ s)
  coordinate s V hV hC :=
    letI := hC
    AddEquiv.ofBijective (sectionValueHom p hp L φ (σ s) (hσ s) hV (Classical.arbitrary V))
      (sectionValueHom_bijective p hp L φ (σ s) (hσ s) hV _)
  coordinate_constant s m := by
    have := Gm.connected s
    exact coverSection_constant p hp L φ (Gm.piece s) (σ s) (hσ s) m _
  coordinate_restrict s V W hV hWV hC hD t := by
    have := hC
    have := hD
    change (coverSection p hp L φ W (sectionRestrict L hWV t)).1 _ =
      (coverSection p hp L φ V t).1 _
    rw [coverSection_restrict]
    exact sectionPoint_const p hp (σ s) (hσ s) hV _ ⟨_, hWV (Classical.arbitrary W).2⟩ _
  transition_eq k t' := by
    have := Gm.overlap_connected k
    change (coverSection p hp L φ _ t').1 (sectionPoint p (σ 0) (hσ 0) _ _) =
      transition ρ k ((coverSection p hp L φ _ t').1 (sectionPoint p (σ 1) (hσ 1) _ _))
    rw [hρ]
    have he : sectionPoint p (σ 0) (hσ 0) (Gm.overlap_le k 0) (Classical.arbitrary (Gm.overlap k)) =
        liftedAction p hp _ (t k)
          (sectionPoint p (σ 1) (hσ 1) (Gm.overlap_le k 1) (Classical.arbitrary (Gm.overlap k))) :=
      Subtype.ext (ht k _ (Classical.arbitrary (Gm.overlap k)).2)
    rw [he, (coverSection p hp L φ _ t').2]

end CoverCoefficients

/-! ### Sections of the regular cover over the two slit pieces (textbook P018r) -/

private theorem nativePiece_simplyConnected (s : Fin 2) : SimplyConnectedSpace (nativePiece s) :=
  have : ContractibleSpace (nativePiece s) := nativeTwoOpenParabolicGeometry.contractible s
  SimplyConnectedSpace.ofContractible _

private theorem nativePiece_locallyPathConnected (s : Fin 2) :
    LocallyPathConnectedSpace (nativePiece s) :=
  (nativeOpen_isOpenEmbedding (slitPiece s)).locallyPathConnectedSpace

/-- The point of `B°` with coarse coordinate `w ∈ ℂ ∖ {0, 1}`. -/
private def planePoint (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) : regularOpen :=
  nativeFiniteCoordinate.symm ⟨w, hw⟩

private theorem nativeFiniteCoordinate_planePoint (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) :
    nativeFiniteCoordinate (planePoint w hw) = ⟨w, hw⟩ :=
  nativeFiniteCoordinate.apply_symm_apply _

/-- A continuous lift through the cover `ℍ° → B°` of the inclusion of a slit piece, with a
prescribed value at one point. -/
private theorem exists_pieceLift (s : Fin 2) (a : nativePiece s) (e : regularLocus)
    (he : regularMkOpen e = a.1) :
    ∃ F : C(nativePiece s, regularLocus), F a = e ∧ ∀ x, regularMkOpen (F x) = x.1 := by
  have := nativePiece_simplyConnected s
  have := nativePiece_locallyPathConnected s
  obtain ⟨F, ⟨h0, h1⟩, -⟩ :=
    isQuotientCoveringMap_regularMkOpen.isCoveringMap.existsUnique_continuousMap_lifts
      ⟨Subtype.val, continuous_subtype_val⟩ a e he
  exact ⟨F, h0, fun x => congrFun h1 x⟩

private theorem ne_quarter : (-1 / 4 : ℂ) ≠ 0 ∧ (-1 / 4 : ℂ) ≠ 1 := by
  constructor <;> norm_num

/-- The base point `-1/4` of the first overlap strip. -/
private def stripBasePoint : regularOpen := planePoint (-1 / 4) ne_quarter

private theorem stripBasePoint_mem (s : Fin 2) : stripBasePoint ∈ nativePiece s := by
  change nativeFiniteCoordinate (planePoint _ _) ∈ slitPiece s
  rw [nativeFiniteCoordinate_planePoint, mem_slitPiece_iff]
  fin_cases s <;> (right; constructor <;> norm_num)

/-- A chosen point of `ℍ°` over the base point. -/
private def stripBaseLift : regularLocus :=
  (isQuotientCoveringMap_regularMkOpen.surjective stripBasePoint).choose

private theorem stripBaseLift_spec : regularMkOpen stripBaseLift = stripBasePoint :=
  (isQuotientCoveringMap_regularMkOpen.surjective stripBasePoint).choose_spec

/-- The lift over the first piece. -/
private def pieceLiftZero : C(nativePiece 0, regularLocus) :=
  (exists_pieceLift 0 ⟨_, stripBasePoint_mem 0⟩ stripBaseLift stripBaseLift_spec).choose

private theorem pieceLiftZero_spec :
    pieceLiftZero ⟨_, stripBasePoint_mem 0⟩ = stripBaseLift ∧
      ∀ x, regularMkOpen (pieceLiftZero x) = x.1 :=
  (exists_pieceLift 0 ⟨_, stripBasePoint_mem 0⟩ stripBaseLift stripBaseLift_spec).choose_spec

/-- The lift over the second piece, agreeing with the first at the base point. -/
private def pieceLiftOne : C(nativePiece 1, regularLocus) :=
  (exists_pieceLift 1 ⟨_, stripBasePoint_mem 1⟩ stripBaseLift stripBaseLift_spec).choose

private theorem pieceLiftOne_spec :
    pieceLiftOne ⟨_, stripBasePoint_mem 1⟩ = stripBaseLift ∧
      ∀ x, regularMkOpen (pieceLiftOne x) = x.1 :=
  (exists_pieceLift 1 ⟨_, stripBasePoint_mem 1⟩ stripBaseLift stripBaseLift_spec).choose_spec

/-- The raw lifts over the two pieces. -/
private def pieceLift : (s : Fin 2) → C(nativePiece s, regularLocus)
  | 0 => pieceLiftZero
  | 1 => pieceLiftOne

private theorem pieceLift_spec (s : Fin 2) (x : nativePiece s) : regularMkOpen (pieceLift s x) = x.1 := by
  fin_cases s
  · exact pieceLiftZero_spec.2 x
  · exact pieceLiftOne_spec.2 x

private theorem pieceLift_base : pieceLift 0 ⟨_, stripBasePoint_mem 0⟩ = pieceLift 1 ⟨_, stripBasePoint_mem 1⟩ :=
  pieceLiftZero_spec.1.trans pieceLiftOne_spec.1.symm

/-- `Γ` acts freely on the regular locus. -/
private theorem regularLocus_smul_injective (z : regularLocus) {g h : Γ} (hgh : g • z = h • z) : g = h := by
  have h1 : (h⁻¹ * g) • z.1 = z.1 := by
    have := congrArg Subtype.val hgh
    change g • z.1 = h • z.1 at this
    rw [mul_smul, this, inv_smul_smul]
  have := z.2 _ h1
  rw [inv_mul_eq_one] at this
  exact this.symm

private theorem pieceLift_same_fiber (x : regularOpen) (h0 : x ∈ nativePiece 0) (h1 : x ∈ nativePiece 1) :
    ∃ g : Γ, pieceLift 0 ⟨x, h0⟩ = g • pieceLift 1 ⟨x, h1⟩ := by
  obtain ⟨g, hg⟩ : pieceLift 0 ⟨x, h0⟩ ∈ MulAction.orbit Γ (pieceLift 1 ⟨x, h1⟩) :=
    isQuotientCoveringMap_regularMkOpen.apply_eq_iff_mem_orbit.mp
      ((pieceLift_spec 0 ⟨x, h0⟩).trans (pieceLift_spec 1 ⟨x, h1⟩).symm)
  exact ⟨g, hg.symm⟩

/-- The points `-1/4, 1/4, 5/4` of the three overlap strips. -/
private def stripPointValue : Fin 3 → ℂ := ![-1 / 4, 1 / 4, 5 / 4]

private theorem stripPointValue_ne (k : Fin 3) : stripPointValue k ≠ 0 ∧ stripPointValue k ≠ 1 := by
  fin_cases k <;> (constructor <;> norm_num [stripPointValue])

private theorem stripPoint_mem (k : Fin 3) :
    planePoint (stripPointValue k) (stripPointValue_ne k) ∈ nativeOverlap k := by
  change nativeFiniteCoordinate (planePoint _ _) ∈ slitComponent k
  rw [nativeFiniteCoordinate_planePoint, mem_slitComponent_iff]
  fin_cases k <;> norm_num [stripSet', stripPointValue]

/-- The raw transition element on the `k`-th overlap strip: `σ₀ = tₖ σ₁` at the strip point. -/
private def rawTransition (k : Fin 3) : Γ :=
  (pieceLift_same_fiber _ (nativeTwoOpenParabolicGeometry.overlap_le k 0 (stripPoint_mem k))
    (nativeTwoOpenParabolicGeometry.overlap_le k 1 (stripPoint_mem k))).choose

/-- On the whole overlap strip the two lifts differ by the raw transition element. -/
private theorem rawTransition_spec (k : Fin 3) (x : regularOpen) (hx : x ∈ nativeOverlap k) :
    pieceLift 0 ⟨x, nativeTwoOpenParabolicGeometry.overlap_le k 0 hx⟩ =
      rawTransition k • pieceLift 1 ⟨x, nativeTwoOpenParabolicGeometry.overlap_le k 1 hx⟩ := by
  have : ConnectedSpace (nativeOverlap k) := nativeTwoOpenParabolicGeometry.overlap_connected k
  let f₁ : nativeOverlap k → regularLocus := fun y =>
    pieceLift 0 ⟨y.1, nativeTwoOpenParabolicGeometry.overlap_le k 0 y.2⟩
  let f₂ : nativeOverlap k → regularLocus := fun y =>
    rawTransition k • pieceLift 1 ⟨y.1, nativeTwoOpenParabolicGeometry.overlap_le k 1 y.2⟩
  have hc₁ : Continuous f₁ :=
    (pieceLift 0).continuous.comp (continuous_inclusion (nativeTwoOpenParabolicGeometry.overlap_le k 0))
  have hc₂ : Continuous f₂ :=
    (isQuotientCoveringMap_regularMkOpen.continuous_const_smul (rawTransition k)).comp
      ((pieceLift 1).continuous.comp
        (continuous_inclusion (nativeTwoOpenParabolicGeometry.overlap_le k 1)))
  have hp : regularMkOpen ∘ f₁ = regularMkOpen ∘ f₂ := by
    funext y
    simp only [Function.comp_apply, f₁, f₂, isQuotientCoveringMap_regularMkOpen.map_smul]
    rw [pieceLift_spec, pieceLift_spec]
  have h := isQuotientCoveringMap_regularMkOpen.isCoveringMap.eq_of_comp_eq hc₁ hc₂ hp
    ⟨_, stripPoint_mem k⟩
    (pieceLift_same_fiber _ (nativeTwoOpenParabolicGeometry.overlap_le k 0 (stripPoint_mem k))
      (nativeTwoOpenParabolicGeometry.overlap_le k 1 (stripPoint_mem k))).choose_spec
  exact congrFun h ⟨x, hx⟩

private theorem rawTransition_zero : rawTransition 0 = 1 := by
  have hx : stripBasePoint ∈ nativeOverlap 0 := stripPoint_mem 0
  have h := rawTransition_spec 0 stripBasePoint hx
  have hb := pieceLift_base
  rw [hb] at h
  exact (regularLocus_smul_injective _ (h.symm.trans (one_smul _ _).symm))

/-! ### The two finite meridians -/

/-- Monodromy of a covering along a path inside the domain of a continuous section. -/
private theorem monodromy_of_section {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) (W : Set B) (τ : W → E) (hτ : Continuous τ)
    (hτp : ∀ w, p (τ w) = w.1) {b b' : B} (γ : Path b b') (hγ : ∀ t, γ t ∈ W)
    (e : p ⁻¹' {b}) (he : e.1 = τ ⟨γ 0, hγ 0⟩) :
    (hp.monodromy (Path.Homotopic.Quotient.mk γ) e).1 = τ ⟨γ 1, hγ 1⟩ := by
  let Γ' : Path e.1 (τ ⟨γ 1, hγ 1⟩) :=
    { toFun := fun t => τ ⟨γ t, hγ t⟩
      continuous_toFun := hτ.comp (γ.continuous.subtype_mk _)
      source' := he.symm
      target' := rfl }
  have hey : τ ⟨γ 1, hγ 1⟩ ∈ p ⁻¹' {b'} := by
    change p _ = b'
    rw [hτp]; exact γ.target
  have := hp.monodromy_eq_of_map_eq (γ := Path.Homotopic.Quotient.mk γ) (ex := e)
    (ey := ⟨τ ⟨γ 1, hγ 1⟩, hey⟩) (Path.Homotopic.Quotient.mk Γ') (by
    rw [← Path.Homotopic.Quotient.mk_map]
    refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_cast γ (show p e.1 = b from e.2)
      (show p (τ ⟨γ 1, hγ 1⟩) = b' from hey))
    congr 1
    ext t
    exact hτp _)
  rw [this]

/-- The point of the circle of radius `1/4` about `c` at angle `θ`. -/
private def arcPoint (c : ℂ) (θ : ℝ) : ℂ := c + ((1 / 4 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)

private theorem arcPoint_re (c : ℂ) (θ : ℝ) : (arcPoint c θ).re = c.re + 1 / 4 * Real.cos θ := by
  simp [arcPoint, Complex.exp_ofReal_mul_I_re]

private theorem arcPoint_im (c : ℂ) (θ : ℝ) : (arcPoint c θ).im = c.im + 1 / 4 * Real.sin θ := by
  simp [arcPoint, Complex.exp_ofReal_mul_I_im]

private theorem arcPoint_ne (c : ℂ) (hc : c = 0 ∨ c = 1) (θ : ℝ) :
    arcPoint c θ ≠ 0 ∧ arcPoint c θ ≠ 1 := by
  have hn : ‖arcPoint c θ - c‖ = 1 / 4 := by
    simp only [arcPoint, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rcases hc with rfl | rfl
  · refine ⟨fun h => by rw [h] at hn; norm_num at hn, fun h => by rw [h] at hn; norm_num at hn⟩
  · refine ⟨fun h => by rw [h] at hn; norm_num at hn, fun h => by rw [h] at hn; norm_num at hn⟩

private theorem arcPoint_mem_slit (c : ℂ) (hc : c = 0 ∨ c = 1) (θ : ℝ) (s : Fin 2)
    (hs : if s = 0 then 0 ≤ Real.sin θ else Real.sin θ ≤ 0) : arcPoint c θ ∈ slitSet s := by
  have hcim : c.im = 0 := by rcases hc with rfl | rfl <;> simp
  have hre : arcPoint c θ ≠ 0 → arcPoint c θ ≠ 1 → Real.sin θ = 0 →
      (arcPoint c θ).re ≠ 0 ∧ (arcPoint c θ).re ≠ 1 := by
    intro _ _ h0
    have hcos : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [h0] at this
      have : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rw [arcPoint_re]
    rcases hc with rfl | rfl <;> rcases hcos with h | h <;> rw [h] <;> norm_num
  obtain ⟨h0, h1⟩ := arcPoint_ne c hc θ
  fin_cases s
  · simp only [Fin.zero_eta, Fin.isValue, if_true] at hs
    rcases hs.lt_or_eq with h | h
    · left; rw [arcPoint_im, hcim]; linarith
    · right; exact hre h0 h1 h.symm
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false] at hs
    rcases hs.lt_or_eq with h | h
    · left; rw [arcPoint_im, hcim]; linarith
    · right; exact hre h0 h1 h

/-- The arc `t ↦ c + e^{i(θ₀ + π t)}/4`, `t ∈ [0, 1]`, as a path in the regular base. -/
private def arcPath (c : ℂ) (hc : c = 0 ∨ c = 1) (θ₀ : ℝ) {b b' : regularBase}
    (hb : PeriodConvention.regularCoarseCoordinate.symm ⟨arcPoint c θ₀, arcPoint_ne c hc θ₀⟩ = b)
    (hb' : PeriodConvention.regularCoarseCoordinate.symm
      ⟨arcPoint c (θ₀ + Real.pi), arcPoint_ne c hc (θ₀ + Real.pi)⟩ = b') : Path b b' where
  toFun t := PeriodConvention.regularCoarseCoordinate.symm
    ⟨arcPoint c (θ₀ + Real.pi * t), arcPoint_ne c hc _⟩
  continuous_toFun := by
    refine PeriodConvention.regularCoarseCoordinate.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    unfold arcPoint
    fun_prop
  source' := by simpa using hb
  target' := by simpa using hb'

private theorem arcPath_apply (c : ℂ) (hc : c = 0 ∨ c = 1) (θ₀ : ℝ) {b b' : regularBase}
    (hb) (hb') (t : unitInterval) :
    arcPath c hc θ₀ (b := b) (b' := b') hb hb' t = PeriodConvention.regularCoarseCoordinate.symm
      ⟨arcPoint c (θ₀ + Real.pi * t), arcPoint_ne c hc _⟩ := rfl

/-- The part of the regular base over a slit piece. -/
private def basePiece (s : Fin 2) : Set regularBase := {b | regularBaseHomeo b ∈ nativePiece s}

/-- The translated lift over a slit piece, as a section on the regular base. -/
private def baseSection (s : Fin 2) (g : Γ) (b : basePiece s) : regularLocus :=
  g • pieceLift s ⟨regularBaseHomeo b.1, b.2⟩

private theorem continuous_baseSection (s : Fin 2) (g : Γ) : Continuous (baseSection s g) :=
  (isQuotientCoveringMap_regularMk.continuous_const_smul g).comp
    ((pieceLift s).continuous.comp ((regularBaseHomeo.continuous.comp continuous_subtype_val).subtype_mk _))

private theorem regularMk_baseSection (s : Fin 2) (g : Γ) (b : basePiece s) :
    regularMk (baseSection s g b) = b.1 := by
  apply regularBaseHomeo.injective
  have h := pieceLift_spec s ⟨regularBaseHomeo b.1, b.2⟩
  rw [regularMkOpen_eq] at h
  simp only [baseSection, isQuotientCoveringMap_regularMk.map_smul]
  exact h

private theorem regularCoarseCoordinate_symm_mem_basePiece (s : Fin 2) (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1)
    (hws : w ∈ slitSet s) :
    PeriodConvention.regularCoarseCoordinate.symm ⟨w, hw⟩ ∈ basePiece s := by
  change nativeFiniteCoordinate (regularBaseHomeo _) ∈ slitPiece s
  rw [mem_slitPiece_iff]
  simpa [nativeFiniteCoordinate] using hws

private theorem planePoint_eq (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) :
    planePoint w hw = regularBaseHomeo (PeriodConvention.regularCoarseCoordinate.symm ⟨w, hw⟩) := rfl

private theorem planePoint_mem_piece (s : Fin 2) (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) (hws : w ∈ slitSet s) :
    planePoint w hw ∈ nativePiece s := by
  change nativeFiniteCoordinate (planePoint w hw) ∈ slitPiece s
  rw [nativeFiniteCoordinate_planePoint, mem_slitPiece_iff]
  exact hws

private theorem arcPoint_two_pi (c : ℂ) : arcPoint c (Real.pi + Real.pi) = arcPoint c 0 := by
  simp only [arcPoint, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  congr 1
  have : ((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private theorem arcPoint_zero (c : ℂ) : arcPoint c 0 = c + ((1 / 4 : ℝ) : ℂ) := by
  simp [arcPoint]

private theorem arcPoint_pi (c : ℂ) : arcPoint c Real.pi = c - ((1 / 4 : ℝ) : ℂ) := by
  simp [arcPoint, Complex.exp_pi_mul_I, sub_eq_add_neg]

private theorem arcPoint_mem_zero (c : ℂ) (hc : c = 0 ∨ c = 1) (s : Fin 2) :
    arcPoint c 0 ∈ slitSet s :=
  arcPoint_mem_slit c hc 0 s (by fin_cases s <;> simp)

private theorem arcPoint_mem_pi (c : ℂ) (hc : c = 0 ∨ c = 1) (s : Fin 2) :
    arcPoint c Real.pi ∈ slitSet s :=
  arcPoint_mem_slit c hc Real.pi s (by fin_cases s <;> simp)

private theorem upperArc_mem (c : ℂ) (hc : c = 0 ∨ c = 1) (t : unitInterval) :
    arcPoint c (0 + Real.pi * t) ∈ slitSet 0 :=
  arcPoint_mem_slit c hc _ 0 (by
    simp only [if_true, zero_add]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (by nlinarith [Real.pi_pos, t.2.2]))

private theorem lowerArc_mem (c : ℂ) (hc : c = 0 ∨ c = 1) (t : unitInterval) :
    arcPoint c (Real.pi + Real.pi * t) ∈ slitSet 1 :=
  arcPoint_mem_slit c hc _ 1 (by
    simp only [Fin.isValue, one_ne_zero, if_false]
    rw [add_comm, Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (by nlinarith [Real.pi_pos, t.2.2])))

private theorem baseSection_eq (s : Fin 2) (g : Γ) (b : regularBase) (hb : b ∈ basePiece s)
    (x : regularOpen) (hx : x ∈ nativePiece s) (h : regularBaseHomeo b = x) :
    baseSection s g ⟨b, hb⟩ = g • pieceLift s ⟨x, hx⟩ := by
  unfold baseSection
  congr 2
  exact Subtype.ext h

private theorem regularBaseHomeo_arcPath (c : ℂ) (hc : c = 0 ∨ c = 1) (θ₀ : ℝ) {b b' : regularBase}
    (hb) (hb') (t : unitInterval) (θ : ℝ) (hθ : arcPoint c (θ₀ + Real.pi * t) = arcPoint c θ) :
    regularBaseHomeo (arcPath c hc θ₀ (b := b) (b' := b') hb hb' t) =
      planePoint (arcPoint c θ) (arcPoint_ne c hc θ) := by
  rw [arcPath_apply, planePoint_eq]
  congr 2
  exact Subtype.ext hθ

/-- The positive finite meridian about `c ∈ {0, 1}` through `c + 1/4`: its endpoint applied to the
lift over the first piece is the second lift translated by `g`, when the two agree at `c - 1/4`
after translation by `g`. -/
private theorem finiteMeridian (c : ℂ) (hc : c = 0 ∨ c = 1) (g : Γ)
    (hmid : pieceLift 0 ⟨planePoint (arcPoint c Real.pi) (arcPoint_ne c hc _),
        planePoint_mem_piece 0 _ _ (arcPoint_mem_pi c hc 0)⟩ =
      g • pieceLift 1 ⟨planePoint (arcPoint c Real.pi) (arcPoint_ne c hc _),
        planePoint_mem_piece 1 _ _ (arcPoint_mem_pi c hc 1)⟩) :
    ∃ α : RiemannSurface.TraversalGroup (regularMk (pieceLift 0
        ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0), planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩)),
      RiemannSurface.IsPositiveMeridian (PeriodConvention.regularCoarseCoordinate (regularMk (pieceLift 0
          ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0), planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩))) c
        (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
          PeriodConvention.regularCoarseCoordinate.continuous⟩ _ α) ∧
      PeriodConvention.regularEndpoint (pieceLift 0
          ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0), planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩) α •
        (pieceLift 0 ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0),
          planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩) =
        g • pieceLift 1 ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0),
          planePoint_mem_piece 1 _ _ (arcPoint_mem_zero c hc 1)⟩ := by
  set z := pieceLift 0 ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0),
    planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩ with hz
  have hb : PeriodConvention.regularCoarseCoordinate.symm ⟨arcPoint c 0, arcPoint_ne c hc 0⟩ =
      regularMk z := by
    apply regularBaseHomeo.injective
    rw [← planePoint_eq]
    have h := pieceLift_spec 0 ⟨planePoint (arcPoint c 0) (arcPoint_ne c hc 0),
      planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0)⟩
    rw [regularMkOpen_eq] at h
    exact h.symm
  let Q := PeriodConvention.regularCoarseCoordinate.symm ⟨arcPoint c Real.pi, arcPoint_ne c hc _⟩
  let upper : Path (regularMk z) Q := arcPath c hc 0 (by simpa using hb) (by simp [Q])
  let lower : Path Q (regularMk z) := arcPath c hc Real.pi rfl (by
    rw [← hb]; congr 2; exact arcPoint_two_pi c)
  let α : RiemannSurface.TraversalGroup (regularMk z) :=
    MulOpposite.op (Path.Homotopic.Quotient.mk (upper.trans lower))
  refine ⟨α, ?_, ?_⟩
  · refine ⟨1 / 4, by norm_num, by norm_num, PeriodConvention.regularCoarseCoordinate (regularMk z),
      ?_, Path.refl _, (upper.trans lower).map PeriodConvention.regularCoarseCoordinate.continuous,
      ?_, ?_⟩
    · rw [← hb, Homeomorph.apply_symm_apply]
      exact arcPoint_zero c
    · intro t
      rw [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs with h
      · rw [arcPath_apply, Homeomorph.apply_symm_apply]
        simp only [arcPoint]
        congr 2
        push_cast
        ring_nf
      · rw [arcPath_apply, Homeomorph.apply_symm_apply]
        simp only [arcPoint]
        congr 2
        push_cast
        ring_nf
    · rw [RiemannSurface.traversalMap_apply]
      change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (upper.trans lower)) _ = _
      rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  · have hU : ∀ t, upper t ∈ basePiece 0 := fun t =>
      regularCoarseCoordinate_symm_mem_basePiece 0 _ _ (upperArc_mem c hc t)
    have hL : ∀ t, lower t ∈ basePiece 1 := fun t =>
      regularCoarseCoordinate_symm_mem_basePiece 1 _ _ (lowerArc_mem c hc t)
    have hcov := isQuotientCoveringMap_regularMk.isCoveringMap
    let e₀ : regularMk ⁻¹' {regularMk z} := ⟨z, rfl⟩
    have hsmul := isQuotientCoveringMap_regularMk.unop_fundamentalGroupToMulOpposite_smul
      (e := e₀) (γ := α.unop)
    change (isQuotientCoveringMap_regularMk.fundamentalGroupToMulOpposite e₀ α.unop).unop • z = _
    rw [hsmul]
    change (hcov.monodromy ((Path.Homotopic.Quotient.mk upper).trans
      (Path.Homotopic.Quotient.mk lower)) e₀).1 = _
    rw [hcov.monodromy_trans_apply]
    have h1 := monodromy_of_section hcov (basePiece 0) (baseSection 0 1) (continuous_baseSection 0 1)
      (regularMk_baseSection 0 1) upper hU e₀ (by
        rw [baseSection_eq 0 1 _ _ _ (planePoint_mem_piece 0 _ _ (arcPoint_mem_zero c hc 0))
          (regularBaseHomeo_arcPath c hc 0 _ _ 0 0 (by simp)), one_smul])
    rw [monodromy_of_section hcov (basePiece 1) (baseSection 1 g) (continuous_baseSection 1 g)
      (regularMk_baseSection 1 g) lower hL _ (by
        rw [h1, baseSection_eq 0 1 _ _ _ (planePoint_mem_piece 0 _ _ (arcPoint_mem_pi c hc 0))
            (regularBaseHomeo_arcPath c hc 0 _ _ 1 Real.pi (by simp)), one_smul, hmid,
          baseSection_eq 1 g _ _ _ (planePoint_mem_piece 1 _ _ (arcPoint_mem_pi c hc 1))
            (regularBaseHomeo_arcPath c hc Real.pi _ _ 0 Real.pi (by simp))])]
    exact baseSection_eq 1 g _ _ _ _
      (regularBaseHomeo_arcPath c hc Real.pi _ _ 1 0 (by simpa using arcPoint_two_pi c))

/-! ### The raw transitions generate `Γ` -/

/-- The image of a continuous section of the regular cover over an open is open. -/
private theorem isOpen_range_section (V : Opens regularOpen) (σ : C(V, regularLocus))
    (hσ : ∀ x, regularMkOpen (σ x) = x.1) : IsOpen (Set.range σ) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, rfl⟩
  obtain ⟨φ, hxφ, hφ⟩ := isQuotientCoveringMap_regularMkOpen.isCoveringMap.isLocalHomeomorph (σ x)
  let O : Set regularLocus := φ.source ∩ regularMkOpen ⁻¹' (Subtype.val '' (σ ⁻¹' φ.source))
  refine ⟨O, ?_, ?_, ?_⟩
  · rintro e ⟨he, ⟨x', hx', hx'e⟩⟩
    refine ⟨x', ?_⟩
    apply φ.injOn hx' he
    rw [← hφ, hσ, hx'e]
  · refine φ.open_source.inter ((V.isOpen.isOpenMap_subtype_val _
      (φ.open_source.preimage σ.continuous)).preimage isQuotientCoveringMap_regularMkOpen.continuous)
  · exact ⟨hxφ, x, hxφ, (hσ x).symm⟩

/-- The subgroup generated by the two raw transitions. -/
private def rawTransitionGroup : Subgroup Γ := Subgroup.closure {rawTransition 1, rawTransition 2}

private theorem rawTransition_mem (k : Fin 3) : rawTransition k ∈ rawTransitionGroup := by
  fin_cases k
  · change rawTransition 0 ∈ _
    rw [rawTransition_zero]; exact one_mem _
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)

private theorem mem_of_lift_eq {h g : Γ} (hh : h ∈ rawTransitionGroup) (s s' : Fin 2)
    (x : nativePiece s) (x' : nativePiece s') (heq : h • pieceLift s x = g • pieceLift s' x') :
    g ∈ rawTransitionGroup := by
  have hxx : x.1 = x'.1 := by
    have := congrArg regularMkOpen heq
    rwa [isQuotientCoveringMap_regularMkOpen.map_smul, isQuotientCoveringMap_regularMkOpen.map_smul,
      pieceLift_spec, pieceLift_spec] at this
  have hov : x.1 ∈ nativePiece 0 ⊓ nativePiece 1 → ∃ k, x.1 ∈ nativeOverlap k := by
    intro hx
    have hc : (⨆ k, nativeOverlap k) = nativePiece 0 ⊓ nativePiece 1 :=
      nativeTwoOpenParabolicGeometry.overlap_cover
    rw [← hc] at hx
    simpa only [Opens.mem_iSup] using hx
  fin_cases s <;> fin_cases s'
  · have : x = x' := Subtype.ext hxx
    subst this
    rw [regularLocus_smul_injective _ heq] at hh
    exact hh
  · obtain ⟨k, hk⟩ := hov ⟨x.2, hxx ▸ x'.2⟩
    have h0 := rawTransition_spec k x.1 hk
    have hx' : x' = ⟨x.1, nativeTwoOpenParabolicGeometry.overlap_le k 1 hk⟩ := Subtype.ext hxx.symm
    subst hx'
    change h • pieceLift 0 ⟨x.1, _⟩ = _ at heq
    rw [h0, smul_smul] at heq
    rw [← regularLocus_smul_injective _ heq]
    exact mul_mem hh (rawTransition_mem k)
  · obtain ⟨k, hk⟩ := hov ⟨hxx ▸ x'.2, x.2⟩
    have h0 := rawTransition_spec k x.1 hk
    have hx' : x' = ⟨x.1, nativeTwoOpenParabolicGeometry.overlap_le k 0 hk⟩ := Subtype.ext hxx.symm
    subst hx'
    change _ = g • pieceLift 0 ⟨x.1, _⟩ at heq
    rw [h0, smul_smul] at heq
    have := regularLocus_smul_injective _ heq
    have hg : g = h * (rawTransition k)⁻¹ := by rw [this]; group
    rw [hg]
    exact mul_mem hh (inv_mem (rawTransition_mem k))
  · have : x = x' := Subtype.ext hxx
    subst this
    rw [regularLocus_smul_injective _ heq] at hh
    exact hh

/-- The raw transitions generate `Γ`: the translates of the two lifts by the generated subgroup
form an open and closed part of the connected regular locus. -/
private theorem rawTransitionGroup_eq_top : rawTransitionGroup = ⊤ := by
  have hconn : ConnectedSpace regularLocus := isConnected_iff_connectedSpace.mp isPathConnected_regularLocus.isConnected
  let S : Set regularLocus := {e | ∃ h ∈ rawTransitionGroup, ∃ s, ∃ x : nativePiece s, e = h • pieceLift s x}
  have hopen : ∀ (P : Γ → Prop), IsOpen {e : regularLocus | ∃ h, P h ∧ ∃ s, ∃ x : nativePiece s,
      e = h • pieceLift s x} := by
    intro P
    have : {e : regularLocus | ∃ h, P h ∧ ∃ s, ∃ x : nativePiece s, e = h • pieceLift s x} =
        ⋃ (h : Γ) (_ : P h) (s : Fin 2), (h⁻¹ • ·) ⁻¹' Set.range (pieceLift s) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨h, hP, s, x, rfl⟩
        exact ⟨h, hP, s, x, by rw [inv_smul_smul]⟩
      · rintro ⟨h, hP, s, x, hx⟩
        exact ⟨h, hP, s, x, by rw [hx, smul_inv_smul]⟩
    rw [this]
    refine isOpen_iUnion fun h => isOpen_iUnion fun _ => isOpen_iUnion fun s => ?_
    exact (isOpen_range_section _ (pieceLift s) (pieceLift_spec s)).preimage
      (isQuotientCoveringMap_regularMkOpen.continuous_const_smul h⁻¹)
  have hcompl : Sᶜ = {e : regularLocus | ∃ h, h ∉ rawTransitionGroup ∧ ∃ s, ∃ x : nativePiece s,
      e = h • pieceLift s x} := by
    ext e
    constructor
    · intro he
      have hcov : regularMkOpen e ∈ nativePiece 0 ⊔ nativePiece 1 := by
        have hc : nativePiece 0 ⊔ nativePiece 1 = ⊤ := nativeTwoOpenParabolicGeometry.cover
        rw [hc]; trivial
      obtain ⟨s, hs⟩ : ∃ s, regularMkOpen e ∈ nativePiece s := by
        rcases hcov with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      obtain ⟨g, hg⟩ : e ∈ MulAction.orbit Γ (pieceLift s ⟨_, hs⟩) :=
        isQuotientCoveringMap_regularMkOpen.apply_eq_iff_mem_orbit.mp
          (pieceLift_spec s ⟨regularMkOpen e, hs⟩).symm
      refine ⟨g, fun hgH => he ⟨g, hgH, s, _, hg.symm⟩, s, _, hg.symm⟩
    · rintro ⟨g, hg, s, x, rfl⟩ ⟨h, hh, s', x', heq⟩
      exact hg (mem_of_lift_eq hh s' s x' x heq.symm)
  have hclopen : IsClopen S := ⟨by
      rw [← isOpen_compl_iff, hcompl]
      exact hopen (fun h => h ∉ rawTransitionGroup),
    hopen (fun h => h ∈ rawTransitionGroup)⟩
  have hne : S.Nonempty := ⟨pieceLift 0 ⟨_, stripBasePoint_mem 0⟩,
    1, one_mem _, 0, _, (one_smul _ _).symm⟩
  have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  rw [eq_top_iff]
  intro g _
  have : g • pieceLift 0 ⟨_, stripBasePoint_mem 0⟩ ∈ S := huniv ▸ Set.mem_univ _
  obtain ⟨h, hh, s, x, heq⟩ := this
  exact mem_of_lift_eq hh s 0 x _ heq.symm

/-! ### The common gauge -/

private theorem planePoint_mem_overlap (k : Fin 3) (w : ℂ) (hw : w ≠ 0 ∧ w ≠ 1) (hwk : w ∈ stripSet' k) :
    planePoint w hw ∈ nativeOverlap k := by
  change nativeFiniteCoordinate (planePoint w hw) ∈ slitComponent k
  rw [nativeFiniteCoordinate_planePoint, mem_slitComponent_iff]
  exact hwk

/-- The endpoint of the positive meridian at `0` is `t₁⁻¹`, so `t₁⁻¹` is conjugate to `a₁`. -/
private theorem rawTransition_one_conj : ∃ w : Γ, (rawTransition 1)⁻¹ = w * a₁ * w⁻¹ := by
  have hpt : planePoint (arcPoint 0 Real.pi) (arcPoint_ne 0 (Or.inl rfl) _) = stripBasePoint := by
    unfold stripBasePoint planePoint
    congr 1
    refine Subtype.ext ?_
    show arcPoint 0 Real.pi = -1 / 4
    rw [arcPoint_pi]; push_cast; ring
  obtain ⟨α, hα, hend⟩ := finiteMeridian 0 (Or.inl rfl) 1 (by
    rw [one_smul]
    convert pieceLift_base using 3)
  obtain ⟨w, hw⟩ := (PeriodConvention.positive_regular_meridian_endpoints _ α).1 hα
  refine ⟨w, ?_⟩
  rw [← hw]
  have hx : planePoint (arcPoint 0 0) (arcPoint_ne 0 (Or.inl rfl) 0) ∈ nativeOverlap 1 :=
    planePoint_mem_overlap 1 _ _ (by rw [arcPoint_zero]; norm_num [stripSet'])
  have ht : pieceLift 0 ⟨_, planePoint_mem_piece 0 _ _ (arcPoint_mem_zero 0 (Or.inl rfl) 0)⟩ =
      rawTransition 1 • pieceLift 1 ⟨_, planePoint_mem_piece 1 _ _ (arcPoint_mem_zero 0 (Or.inl rfl) 1)⟩ :=
    rawTransition_spec 1 _ hx
  rw [one_smul] at hend
  apply regularLocus_smul_injective (pieceLift 0 ⟨_, planePoint_mem_piece 0 _ _ (arcPoint_mem_zero 0 (Or.inl rfl) 0)⟩)
  rw [hend]
  conv_lhs => rw [ht]
  rw [inv_smul_smul]

/-- The endpoint of the positive meridian at `1` is `t₁ t₂⁻¹`, so it is conjugate to `a₂`. -/
private theorem rawTransition_two_conj :
    ∃ w : Γ, rawTransition 1 * (rawTransition 2)⁻¹ = w * a₂ * w⁻¹ := by
  have hm : planePoint (arcPoint 1 Real.pi) (arcPoint_ne 1 (Or.inr rfl) _) ∈ nativeOverlap 1 :=
    planePoint_mem_overlap 1 _ _ (by rw [arcPoint_pi]; norm_num [stripSet'])
  obtain ⟨α, hα, hend⟩ := finiteMeridian 1 (Or.inr rfl) (rawTransition 1)
    (rawTransition_spec 1 _ hm)
  obtain ⟨w, hw⟩ := (PeriodConvention.positive_regular_meridian_endpoints _ α).2 hα
  refine ⟨w, ?_⟩
  rw [← hw]
  have hx : planePoint (arcPoint 1 0) (arcPoint_ne 1 (Or.inr rfl) 0) ∈ nativeOverlap 2 :=
    planePoint_mem_overlap 2 _ _ (by
      rw [arcPoint_zero, show stripSet' 2 = {w : ℂ | 1 < w.re} from rfl]; norm_num)
  have ht : pieceLift 0 ⟨_, planePoint_mem_piece 0 _ _ (arcPoint_mem_zero 1 (Or.inr rfl) 0)⟩ =
      rawTransition 2 • pieceLift 1 ⟨_, planePoint_mem_piece 1 _ _ (arcPoint_mem_zero 1 (Or.inr rfl) 1)⟩ :=
    rawTransition_spec 2 _ hx
  apply regularLocus_smul_injective (pieceLift 0 ⟨_, planePoint_mem_piece 0 _ _ (arcPoint_mem_zero 1 (Or.inr rfl) 0)⟩)
  rw [hend]
  conv_lhs => rw [ht]
  rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- Two conjugates of `a₁` and `a₂` generating `Γ = C₃ * C₄` are simultaneously conjugate to
`a₁` and `a₂`. -/
private theorem common_conjugator (x y g h : Γ) (hx : x = g * a₁ * g⁻¹) (hy : y = h * a₂ * h⁻¹)
    (hgen : Subgroup.closure {x, y} = ⊤) : ∃ c : Γ, x = c * a₁ * c⁻¹ ∧ y = c * a₂ * c⁻¹ := by
  let t := g⁻¹ * h
  let K := Subgroup.closure
    (Set.range (Monoid.Coprod.inl : Multiplicative (ZMod 3) →* Γ) ∪
     Set.range (fun b : Multiplicative (ZMod 4) => t * Monoid.Coprod.inr b * t⁻¹))
  have hK : K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subgroup.closure {x, y} ≤ K.map (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · refine ⟨a₁, Subgroup.subset_closure (Or.inl ⟨Multiplicative.ofAdd 1, rfl⟩), ?_⟩
        simp [hx]
      · refine ⟨t * a₂ * t⁻¹, Subgroup.subset_closure (Or.inr ⟨Multiplicative.ofAdd 1, rfl⟩), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hy, t]
        group
    obtain ⟨z', hz', hzz⟩ := hle (hgen ▸ Subgroup.mem_top (g * z * g⁻¹))
    have : z' = z := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hzz
      have := congrArg (fun u => g⁻¹ * u * g) hzz
      simpa [mul_assoc] using this
    rwa [← this]
  have : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  obtain ⟨a, b, hab⟩ := (Monoid.Coprod.conjugate_factors_generate_iff t).mp hK
  have ha : Monoid.Coprod.inl a * a₁ * (Monoid.Coprod.inl a)⁻¹ = a₁ := by
    unfold a₁
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    simp
  have hb : Monoid.Coprod.inr b * a₂ * (Monoid.Coprod.inr b)⁻¹ = a₂ := by
    unfold a₂
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    simp
  have hh : h = g * (Monoid.Coprod.inl a * Monoid.Coprod.inr b) := by
    rw [← hab]
    dsimp [t]
    group
  refine ⟨g * Monoid.Coprod.inl a, ?_, ?_⟩
  · rw [hx]
    calc
      g * a₁ * g⁻¹ = g * (Monoid.Coprod.inl a * a₁ * (Monoid.Coprod.inl a)⁻¹) * g⁻¹ := by rw [ha]
      _ = _ := by group
  · rw [hy, hh]
    calc
      _ = (g * Monoid.Coprod.inl a) * (Monoid.Coprod.inr b * a₂ * (Monoid.Coprod.inr b)⁻¹) *
          (g * Monoid.Coprod.inl a)⁻¹ := by group
      _ = _ := by rw [hb]

/-- The raw transitions in a common gauge: `t₁ = c a₁⁻¹ c⁻¹`, `t₂ = c (a₁ a₂)⁻¹ c⁻¹`. -/
private theorem exists_nativeGauge :
    ∃ c : Γ, rawTransition 1 = c * a₁⁻¹ * c⁻¹ ∧ rawTransition 2 = c * (a₁ * a₂)⁻¹ * c⁻¹ := by
  obtain ⟨g, hg⟩ := rawTransition_one_conj
  obtain ⟨h, hh⟩ := rawTransition_two_conj
  have hgen : Subgroup.closure {(rawTransition 1)⁻¹, rawTransition 1 * (rawTransition 2)⁻¹} = ⊤ := by
    rw [eq_top_iff, ← rawTransitionGroup_eq_top, rawTransitionGroup, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · have := inv_mem (Subgroup.subset_closure (Set.mem_insert (rawTransition 1)⁻¹
        {rawTransition 1 * (rawTransition 2)⁻¹}) :
        (rawTransition 1)⁻¹ ∈ Subgroup.closure _)
      rwa [inv_inv] at this
    · have h1 : (rawTransition 1)⁻¹ ∈ Subgroup.closure {(rawTransition 1)⁻¹,
          rawTransition 1 * (rawTransition 2)⁻¹} := Subgroup.subset_closure (Set.mem_insert _ _)
      have h2 : rawTransition 1 * (rawTransition 2)⁻¹ ∈ Subgroup.closure {(rawTransition 1)⁻¹,
          rawTransition 1 * (rawTransition 2)⁻¹} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have := inv_mem (mul_mem h1 h2)
      simpa [mul_assoc] using this
  obtain ⟨c, hc1, hc2⟩ := common_conjugator _ _ g h hg hh hgen
  refine ⟨c, ?_, ?_⟩
  · have := congrArg (·⁻¹) hc1
    simpa [mul_assoc] using this
  · have h2 : rawTransition 2 = (rawTransition 1 * (rawTransition 2)⁻¹)⁻¹ * rawTransition 1 := by group
    have h1' : rawTransition 1 = c * a₁⁻¹ * c⁻¹ := by
      have := congrArg (·⁻¹) hc1
      simpa [mul_assoc] using this
    rw [h2, hc2, h1']
    group

/-- The gauge element. -/
private def nativeGauge : Γ := exists_nativeGauge.choose

/-- The lifts over the two pieces in the common gauge. -/
private def nativeLift (s : Fin 2) : C(nativePiece s, regularLocus) :=
  ⟨fun x => nativeGauge⁻¹ • pieceLift s x,
    (isQuotientCoveringMap_regularMkOpen.continuous_const_smul _).comp (pieceLift s).continuous⟩

private theorem nativeLift_spec (s : Fin 2) (x : nativePiece s) : regularMkOpen (nativeLift s x) = x.1 := by
  change regularMkOpen (nativeGauge⁻¹ • pieceLift s x) = x.1
  rw [isQuotientCoveringMap_regularMkOpen.map_smul, pieceLift_spec]

/-- The three transitions in the common gauge: `1, a₁⁻¹, (a₁ a₂)⁻¹`. -/
private def nativeTransition : Fin 3 → Γ := ![1, a₁⁻¹, (a₁ * a₂)⁻¹]

private theorem nativeTransition_spec (k : Fin 3) (x : regularOpen) (hx : x ∈ nativeOverlap k) :
    nativeLift 0 ⟨x, nativeTwoOpenParabolicGeometry.overlap_le k 0 hx⟩ =
      nativeTransition k • nativeLift 1 ⟨x, nativeTwoOpenParabolicGeometry.overlap_le k 1 hx⟩ := by
  change nativeGauge⁻¹ • pieceLift 0 _ = nativeTransition k • nativeGauge⁻¹ • pieceLift 1 _
  rw [rawTransition_spec k x hx, smul_smul, smul_smul]
  congr 1
  obtain ⟨h1, h2⟩ := exists_nativeGauge.choose_spec
  fin_cases k
  · change nativeGauge⁻¹ * rawTransition 0 = 1 * nativeGauge⁻¹
    rw [rawTransition_zero]; group
  · change nativeGauge⁻¹ * rawTransition 1 = a₁⁻¹ * nativeGauge⁻¹
    rw [h1]; unfold nativeGauge; group
  · change nativeGauge⁻¹ * rawTransition 2 = (a₁ * a₂)⁻¹ * nativeGauge⁻¹
    rw [h2]; unfold nativeGauge; group

/-! ### The degree-one and degree-two coordinates and the peripheral matrices -/

open scoped Matrix

/-- The dual coordinates of `H¹(T⁴; ℤ)` in the ordered homology basis. -/
def nativeParabolicOneCoordinate : TorusCohomology 1 ≃+ (Fin 4 → ℤ) :=
  (torusCohomologyDual 0).trans (dualCoords (coordinateH1Equiv 4).symm).toAddEquiv

/-- The dual coordinates of `H²(T⁴; ℤ)` in the ordered homology basis. -/
def nativeParabolicTwoCoordinate : TorusCohomology 2 ≃+ (Fin 6 → ℤ) :=
  (torusCohomologyDual 1).trans (dualCoords coordinateTorusH2Coordinates).toAddEquiv

/-- The action of `F₂` on `H¹(T⁴; ℤ)` read in the dual coordinates. -/
def nativeParabolicOneAction : FreeGroup (Fin 2) →* Multiplicative ((Fin 4 → ℤ) ≃+ (Fin 4 → ℤ)) :=
  coordinateAction nativeParabolicOneCoordinate (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology 1))

/-- The action of `F₂` on `H²(T⁴; ℤ)` read in the dual coordinates. -/
def nativeParabolicTwoAction : FreeGroup (Fin 2) →* Multiplicative ((Fin 6 → ℤ) ≃+ (Fin 6 → ℤ)) :=
  coordinateAction nativeParabolicTwoCoordinate (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology 2))

/-- Precomposition with a linear map of matrix `E` in the coordinates acts on dual coordinates by
`Eᵀ`. -/
private theorem dualCoords_comp {r b : ℕ} (coords : TorusHomology b ≃ₗ[ℤ] (Fin r → ℤ))
    (f : TorusHomology b →ₗ[ℤ] TorusHomology b) (E : Matrix (Fin r) (Fin r) ℤ)
    (hE : ∀ a, coords (f a) = E *ᵥ coords a) (φ : Module.Dual ℤ (TorusHomology b)) :
    dualCoords coords (φ.comp f) = Eᵀ *ᵥ dualCoords coords φ := by
  set z := dualCoords coords φ with hz
  have hφ : φ = (dualCoords coords).symm z := by rw [hz, LinearEquiv.symm_apply_apply]
  have hcomp : φ.comp f = (dualCoords coords).symm (z ᵥ* E) := by
    ext a
    rw [LinearMap.comp_apply, hφ, dualCoords_symm_apply, dualCoords_symm_apply, hE,
      Matrix.dotProduct_mulVec]
  rw [hcomp, LinearEquiv.apply_symm_apply, Matrix.mulVec_transpose]

private theorem nativeParabolicOneCoordinate_smul (g : Γ) (m : TorusCohomology 1) :
    nativeParabolicOneCoordinate (g • m) =
      ((paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ))ᵀ *ᵥ nativeParabolicOneCoordinate m := by
  change dualCoords _ (torusCohomologyDual 0 (g • m)) = _ *ᵥ dualCoords _ (torusCohomologyDual 0 m)
  rw [torusCohomologyDual_smul, singularHomologyMap_torusActionMap]
  exact dualCoords_comp _ _ _ (fun a => by
    obtain ⟨v, rfl⟩ := (coordinateH1Equiv 4).surjective a
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, singularHomologyMap_one]
    exact coordinateH1_matrix_natural _ v) _

private theorem nativeParabolicTwoCoordinate_smul (g : Γ) (m : TorusCohomology 2) :
    nativeParabolicTwoCoordinate (g • m) =
      (LocalSystemMatrices.exteriorSquare (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ))ᵀ *ᵥ
        nativeParabolicTwoCoordinate m := by
  change dualCoords _ (torusCohomologyDual 1 (g • m)) = _ *ᵥ dualCoords _ (torusCohomologyDual 1 m)
  rw [torusCohomologyDual_smul, singularHomologyMap_torusActionMap]
  exact dualCoords_comp _ _ _ (fun a => coordinateTorusH2Coordinates_matrix _ a) _

private theorem nativeParabolicEndpoint_of_zero : nativeParabolicEndpoint (FreeGroup.of 0) = a₁ :=
  nativeTraversalMarking.2.1

private theorem nativeParabolicEndpoint_of_one : nativeParabolicEndpoint (FreeGroup.of 1) = a₂ :=
  nativeTraversalMarking.2.2.1

private theorem nativeParabolicOneAction_apply (g : FreeGroup (Fin 2)) (x : Fin 4 → ℤ) :
    (nativeParabolicOneAction g).toAdd x =
      nativeParabolicOneCoordinate (nativeParabolicEndpoint g • nativeParabolicOneCoordinate.symm x) :=
  rfl

private theorem nativeParabolicTwoAction_apply (g : FreeGroup (Fin 2)) (x : Fin 6 → ℤ) :
    (nativeParabolicTwoAction g).toAdd x =
      nativeParabolicTwoCoordinate (nativeParabolicEndpoint g • nativeParabolicTwoCoordinate.symm x) :=
  rfl

private theorem nativeParabolicOneAction_of_zero (x : Fin 4 → ℤ) :
    (nativeParabolicOneAction (FreeGroup.of 0)).toAdd x = T₁ *ᵥ x := by
  rw [nativeParabolicOneAction_apply, nativeParabolicEndpoint_of_zero, nativeParabolicOneCoordinate_smul,
    linRep_a₁_inv, ← T₁_eq, AddEquiv.apply_symm_apply]

private theorem nativeParabolicOneAction_of_one (x : Fin 4 → ℤ) :
    (nativeParabolicOneAction (FreeGroup.of 1)).toAdd x = T₂ *ᵥ x := by
  rw [nativeParabolicOneAction_apply, nativeParabolicEndpoint_of_one, nativeParabolicOneCoordinate_smul,
    linRep_a₂_inv, ← T₂_eq, AddEquiv.apply_symm_apply]

private theorem nativeParabolicTwoAction_of_zero (x : Fin 6 → ℤ) :
    (nativeParabolicTwoAction (FreeGroup.of 0)).toAdd x = wedge2 T₁ *ᵥ x := by
  rw [nativeParabolicTwoAction_apply, nativeParabolicEndpoint_of_zero, nativeParabolicTwoCoordinate_smul,
    linRep_a₁_inv, exteriorSquare_transpose, ← T₁_eq, ← wedge2_eq_exteriorSquare,
    AddEquiv.apply_symm_apply]

private theorem nativeParabolicTwoAction_of_one (x : Fin 6 → ℤ) :
    (nativeParabolicTwoAction (FreeGroup.of 1)).toAdd x = wedge2 T₂ *ᵥ x := by
  rw [nativeParabolicTwoAction_apply, nativeParabolicEndpoint_of_one, nativeParabolicTwoCoordinate_smul,
    linRep_a₂_inv, exteriorSquare_transpose, ← T₂_eq, ← wedge2_eq_exteriorSquare,
    AddEquiv.apply_symm_apply]

/-- In a matrix action of `F₂` with `a₁ ↦ A`, `a₂ ↦ B`, the cusp loop `(a₁ a₂)⁻¹` acts by any
matrix `C` with `A B C = 1`. -/
private theorem matrixAction_cusp {r : ℕ} (ρ : FreeGroup (Fin 2) →* Multiplicative ((Fin r → ℤ) ≃+ (Fin r → ℤ)))
    (A B C : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ x, (ρ (FreeGroup.of 0)).toAdd x = A *ᵥ x)
    (hB : ∀ x, (ρ (FreeGroup.of 1)).toAdd x = B *ᵥ x) (hC : A * B * C = 1) (x : Fin r → ℤ) :
    (ρ (FreeGroup.of 0 * FreeGroup.of 1)⁻¹).toAdd x = C *ᵥ x := by
  rw [map_inv]
  change (ρ (FreeGroup.of 0 * FreeGroup.of 1)).toAdd.symm x = C *ᵥ x
  rw [AddEquiv.symm_apply_eq, map_mul]
  change x = (ρ (FreeGroup.of 0)).toAdd ((ρ (FreeGroup.of 1)).toAdd (C *ᵥ x))
  rw [hB, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec]

theorem nativeParabolicOneAction_matrix : ∀ (j : Fin 3) (x : Fin 4 → ℤ),
    (nativeParabolicOneAction (AddEquiv.Parabolic.punctureLoop j)).toAdd x =
      ((![T₀, T₁, T₂] : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ) j).mulVec x := by
  intro j x
  fin_cases j
  · exact matrixAction_cusp _ T₁ T₂ T₀ nativeParabolicOneAction_of_zero nativeParabolicOneAction_of_one
      T₁_mul_T₂_mul_T₀ x
  · exact nativeParabolicOneAction_of_zero x
  · exact nativeParabolicOneAction_of_one x

theorem nativeParabolicTwoAction_matrix : ∀ (j : Fin 3) (x : Fin 6 → ℤ),
    (nativeParabolicTwoAction (AddEquiv.Parabolic.punctureLoop j)).toAdd x =
      (wedge2 ((![T₀, T₁, T₂] : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ) j)).mulVec x := by
  intro j x
  fin_cases j
  · exact matrixAction_cusp _ (wedge2 T₁) (wedge2 T₂) (wedge2 T₀) nativeParabolicTwoAction_of_zero
      nativeParabolicTwoAction_of_one (by rw [wedge2_T₁, wedge2_T₂, wedge2_T₀]; decide) x
  · exact nativeParabolicTwoAction_of_zero x
  · exact nativeParabolicTwoAction_of_one x

/-! ### The native coefficient data -/

/-- The reflected marking `a₁ ↦ a₁⁻¹`, `a₂ ↦ a₁ a₂⁻¹ a₁⁻¹`, which inverts `a₁` and `a₁ a₂`. -/
private def nativeTwist : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![(FreeGroup.of 0)⁻¹, FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹]

/-- The action of `F₂` on `Hᵇ⁺¹(T⁴; ℤ)` through the reflected marking. -/
private def nativeTwistedAction (b : Fin 2) :
    FreeGroup (Fin 2) →* Multiplicative (TorusCohomology (b.val + 1) ≃+ TorusCohomology (b.val + 1)) :=
  (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1))).comp nativeTwist

private theorem nativeTwistedAction_transition (b : Fin 2) (k : Fin 3) (m : TorusCohomology (b.val + 1)) :
    transition (nativeTwistedAction b) k m = nativeTransition k • m := by
  fin_cases k
  · change m = (1 : Γ) • m
    rw [one_smul]
  · change nativeParabolicEndpoint (nativeTwist (FreeGroup.of 0)) • m = a₁⁻¹ • m
    simp [nativeTwist, nativeParabolicEndpoint_of_zero]
  · change nativeParabolicEndpoint (nativeTwist (FreeGroup.of 0 * FreeGroup.of 1)) • m = (a₁ * a₂)⁻¹ • m
    congr 1
    simp only [nativeTwist, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, nativeParabolicEndpoint_of_zero,
      nativeParabolicEndpoint_of_one]
    group

/-- The coefficient data in the gauge of the two lifts, for the reflected action. -/
private def nativeTwistedCoefficients (b : Fin 2) :
    TwoOpenParabolicCoefficients regularOpen (RegularSheaf 0 b.val) (nativeTwistedAction b)
      nativeTwoOpenParabolicGeometry :=
  coverCoefficients regularOpen (RegularSheaf 0 b.val) nativeTwoOpenParabolicGeometry regularMkOpen
    isQuotientCoveringMap_regularMkOpen (regularSheafIso 0 b.val) nativeLift nativeLift_spec
    nativeTransition nativeTransition_spec (nativeTwistedAction b) (nativeTwistedAction_transition b)

/-- The additive involution `x ↦ J x` of `ℤʳ` for a matrix with `J² = 1`. -/
private def matrixInvolution {r : ℕ} (J : Matrix (Fin r) (Fin r) ℤ) (hJ : J * J = 1) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun x := J *ᵥ x
  invFun x := J *ᵥ x
  left_inv x := by simp only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  right_inv x := by simp only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add J x y

private theorem matrixAction_inv {r : ℕ} (ρ : FreeGroup (Fin 2) →* Multiplicative ((Fin r → ℤ) ≃+ (Fin r → ℤ)))
    (g : FreeGroup (Fin 2)) (M M' : Matrix (Fin r) (Fin r) ℤ) (hM : ∀ x, (ρ g).toAdd x = M *ᵥ x)
    (hMM : M * M' = 1) (x : Fin r → ℤ) : (ρ g⁻¹).toAdd x = M' *ᵥ x := by
  rw [map_inv]
  change (ρ g).toAdd.symm x = M' *ᵥ x
  rw [AddEquiv.symm_apply_eq, hM, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]

/-- A matrix action of `F₂` with `a₁ ↦ A`, `a₂ ↦ B` composed with the reflected marking is its
conjugate by an involution `J` with `J A J = A²` and `J B J = A B³ A²`. -/
private theorem twist_intertwine {r : ℕ}
    (ρ : FreeGroup (Fin 2) →* Multiplicative ((Fin r → ℤ) ≃+ (Fin r → ℤ)))
    (A B J : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ x, (ρ (FreeGroup.of 0)).toAdd x = A *ᵥ x)
    (hB : ∀ x, (ρ (FreeGroup.of 1)).toAdd x = B *ᵥ x) (hA3 : A ^ 3 = 1) (hB4 : B ^ 4 = 1)
    (hJ : J * J = 1) (h0 : A ^ 2 = J * A * J) (h1 : A * B ^ 3 * A ^ 2 = J * B * J) :
    ρ.comp nativeTwist = coordinateAction (matrixInvolution J hJ) ρ := by
  have hAi : ∀ x, (ρ (FreeGroup.of 0)⁻¹).toAdd x = A ^ 2 *ᵥ x :=
    matrixAction_inv ρ _ A (A ^ 2) hA (by rw [← pow_succ', hA3])
  have hBi : ∀ x, (ρ (FreeGroup.of 1)⁻¹).toAdd x = B ^ 3 *ᵥ x :=
    matrixAction_inv ρ _ B (B ^ 3) hB (by rw [← pow_succ', hB4])
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro x
  change (ρ (nativeTwist (FreeGroup.of i))).toAdd x = J *ᵥ (ρ (FreeGroup.of i)).toAdd (J *ᵥ x)
  fin_cases i
  · change (ρ (FreeGroup.of 0)⁻¹).toAdd x = J *ᵥ (ρ (FreeGroup.of 0)).toAdd (J *ᵥ x)
    rw [hAi, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0]
  · change (ρ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)).toAdd x =
      J *ᵥ (ρ (FreeGroup.of 1)).toAdd (J *ᵥ x)
    rw [ρ.map_mul, ρ.map_mul]
    change (ρ (FreeGroup.of 0)).toAdd ((ρ (FreeGroup.of 1)⁻¹).toAdd
      ((ρ (FreeGroup.of 0)⁻¹).toAdd x)) = _
    rw [hAi, hBi, hA, hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1]

/-- The matrix of the reflection on `H¹(T⁴; ℤ)` in the dual coordinates. -/
private def nativeReflectionOne : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 6, 0; 0, -1, 1, 1; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The matrix of the reflection on `H²(T⁴; ℤ)` in the dual coordinates, `∧² J`. -/
private def nativeReflectionTwo : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, -1, 6, 0, 6; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 6; 0, 0, 0, -1, 0, -1;
    0, 0, 0, 0, -1, 1; 0, 0, 0, 0, 0, 1]

private theorem nativeReflectionOne_sq : nativeReflectionOne * nativeReflectionOne = 1 := by decide

private theorem nativeReflectionTwo_sq : nativeReflectionTwo * nativeReflectionTwo = 1 := by decide

/-- The coordinate intertwiner of the reflected and the literal actions. -/
private def nativeIntertwiner : (b : Fin 2) → TorusCohomology (b.val + 1) ≃+ TorusCohomology (b.val + 1)
  | 0 => nativeParabolicOneCoordinate.trans
      ((matrixInvolution nativeReflectionOne nativeReflectionOne_sq).trans nativeParabolicOneCoordinate.symm)
  | 1 => nativeParabolicTwoCoordinate.trans
      ((matrixInvolution nativeReflectionTwo nativeReflectionTwo_sq).trans nativeParabolicTwoCoordinate.symm)

private theorem nativeIntertwiner_spec (b : Fin 2) (g : FreeGroup (Fin 2)) (m : TorusCohomology (b.val + 1)) :
    nativeIntertwiner b ((nativeTwistedAction b g).toAdd m) =
      (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1)) g).toAdd
        (nativeIntertwiner b m) := by
  fin_cases b
  · have h := congrArg (fun ρ : FreeGroup (Fin 2) →* _ => (ρ g).toAdd (nativeParabolicOneCoordinate m))
      (twist_intertwine nativeParabolicOneAction T₁ T₂ nativeReflectionOne nativeParabolicOneAction_of_zero
        nativeParabolicOneAction_of_one T₁_pow_three T₂_pow_four nativeReflectionOne_sq
        (by decide) (by decide))
    simp only [MonoidHom.comp_apply] at h
    apply nativeParabolicOneCoordinate.injective
    change nativeParabolicOneCoordinate (nativeParabolicOneCoordinate.symm
        (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate (nativeTwist g • m))) =
      nativeParabolicOneCoordinate (g • nativeParabolicOneCoordinate.symm
        (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate m))
    rw [AddEquiv.apply_symm_apply]
    have h' : (nativeParabolicOneAction (nativeTwist g)).toAdd (nativeParabolicOneCoordinate m) =
        nativeParabolicOneCoordinate (nativeTwist g • m) := by
      change nativeParabolicOneCoordinate (nativeTwist g • nativeParabolicOneCoordinate.symm
        (nativeParabolicOneCoordinate m)) = _
      rw [AddEquiv.symm_apply_apply]
    rw [← h', h]
    change nativeReflectionOne *ᵥ (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate (g •
      nativeParabolicOneCoordinate.symm (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate m))) = _
    rw [Matrix.mulVec_mulVec, nativeReflectionOne_sq, Matrix.one_mulVec]
  · have h := congrArg (fun ρ : FreeGroup (Fin 2) →* _ => (ρ g).toAdd (nativeParabolicTwoCoordinate m))
      (twist_intertwine nativeParabolicTwoAction (wedge2 T₁) (wedge2 T₂) nativeReflectionTwo
        nativeParabolicTwoAction_of_zero nativeParabolicTwoAction_of_one wedge2_T₁_pow_three
        wedge2_T₂_pow_four nativeReflectionTwo_sq
        (by rw [wedge2_T₁]; decide) (by rw [wedge2_T₁, wedge2_T₂]; decide))
    simp only [MonoidHom.comp_apply] at h
    apply nativeParabolicTwoCoordinate.injective
    change nativeParabolicTwoCoordinate (nativeParabolicTwoCoordinate.symm
        (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate (nativeTwist g • m))) =
      nativeParabolicTwoCoordinate (g • nativeParabolicTwoCoordinate.symm
        (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate m))
    rw [AddEquiv.apply_symm_apply]
    have h' : (nativeParabolicTwoAction (nativeTwist g)).toAdd (nativeParabolicTwoCoordinate m) =
        nativeParabolicTwoCoordinate (nativeTwist g • m) := by
      change nativeParabolicTwoCoordinate (nativeTwist g • nativeParabolicTwoCoordinate.symm
        (nativeParabolicTwoCoordinate m)) = _
      rw [AddEquiv.symm_apply_apply]
    rw [← h', h]
    change nativeReflectionTwo *ᵥ (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate (g •
      nativeParabolicTwoCoordinate.symm (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate m))) = _
    rw [Matrix.mulVec_mulVec, nativeReflectionTwo_sq, Matrix.one_mulVec]

/-- The trivializations of the actual regular sheaf `Rᵇ⁺¹ f_* ℤ|_{B°}` on the two slit pieces, the
section coordinates and the transitions `1, S₁, S₁ S₂` for the literal action of `F₂` through the
marked endpoints. -/
def nativeTwoOpenParabolicCoefficients (b : Fin 2) :
    TopCat.Sheaf.Parabolic.TwoOpenParabolicCoefficients regularOpen (RegularSheaf 0 b.val)
      (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1)))
      nativeTwoOpenParabolicGeometry :=
  (TwoOpenParabolicData.coefficientEquiv regularOpen (RegularSheaf 0 b.val) (nativeTwistedAction b)
    (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1)))
    (nativeIntertwiner b) (nativeIntertwiner_spec b)
    ⟨nativeTwoOpenParabolicGeometry, nativeTwistedCoefficients b⟩).coefficients

/-! ### The native finite-cover data (textbook P018p) -/

/-- The two-open parabolic data of the actual regular sheaf `Rᵇ⁺¹ f_* ℤ|_{B°}` for the literal
action of `F₂` through the marked endpoints. -/
def nativeParabolicFiniteCoverData (b : Fin 2) :
    TopCat.Sheaf.Parabolic.TwoOpenParabolicData regularOpen
      (RegularSheaf 0 b.val)
      (DistribMulAction.toAddAut (FreeGroup (Fin 2))
        (TorusCohomology (b.val + 1))) :=
  ⟨nativeTwoOpenParabolicGeometry, nativeTwoOpenParabolicCoefficients b⟩

/-! ### The endpoint values at the peripheral loops (textbook P018c) -/

/-- The endpoint homomorphism takes the peripheral loops `w₀ = (s₁ s₂)⁻¹, w₁ = s₁, w₂ = s₂` to
`a₀, a₁, a₂`, equation (18c). -/
theorem nativeParabolicEndpoint_puncture (i : Fin 3) :
    nativeParabolicEndpoint (AddEquiv.Parabolic.punctureLoop i) = (![a₀, a₁, a₂] : Fin 3 → Γ) i := by
  obtain ⟨h1, h2, h0, -⟩ := nativeTraversalMarking.property
  fin_cases i
  · change PeriodConvention.regularEndpoint nativeMarkingBasepoint
      (nativeTraversalMarking.val ((FreeGroup.of 0 * FreeGroup.of 1)⁻¹)) = a₀
    rw [map_inv, map_mul]
    exact h0
  · exact h1
  · exact h2

/-! ### The three-puncture marking (textbook P018f, P018g) -/

/-- The fundamental group of a space homeomorphic to the punctured plane is cyclic, at every base
point. -/
private theorem exists_zpowers_eq_top_of_homeomorph {Y : Type} [TopologicalSpace Y]
    (e : Y ≃ₜ PuncturedPlaneCyclic.Plane) (y : Y) :
    ∃ g : FundamentalGroup Y y, Subgroup.zpowers g = ⊤ := by
  let τ : Path PuncturedPlaneCyclic.base (e y) := PathConnectedSpace.somePath _ _
  let φ : FundamentalGroup PuncturedPlaneCyclic.Plane PuncturedPlaneCyclic.base ≃*
      FundamentalGroup Y y :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).trans
      (FundamentalGroup.mulEquivOfHomeomorph e.symm (e.symm_apply_apply y))
  refine ⟨φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk PuncturedPlaneCyclic.meridian)),
    ?_⟩
  rw [show φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk PuncturedPlaneCyclic.meridian)) =
      φ.toMonoidHom (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk PuncturedPlaneCyclic.meridian)) from rfl,
    ← MonoidHom.map_zpowers, PuncturedPlaneCyclic.zpowers_meridian_eq_top,
    ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.2 φ.surjective

/-- A homomorphism from a cyclic group to `ℤ` taking some element to `1` is bijective. -/
private theorem bijective_of_zpowers_eq_top {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hcyc : ∃ g : G, Subgroup.zpowers g = ⊤) (γ : G) (hγ : φ γ = Multiplicative.ofAdd 1) :
    Function.Bijective φ := by
  obtain ⟨g, hg⟩ := hcyc
  have hgen : ∀ δ : G, ∃ n : ℤ, g ^ n = δ := fun δ =>
    Subgroup.mem_zpowers_iff.1 (hg ▸ Subgroup.mem_top δ)
  obtain ⟨k, hk⟩ := hgen γ
  have hkw : Multiplicative.toAdd (φ g) * k = 1 := by
    have := congrArg Multiplicative.toAdd hγ
    rw [← hk, map_zpow, toAdd_zpow] at this
    simpa [mul_comm] using this
  have hu : Multiplicative.toAdd (φ g) = 1 ∨ Multiplicative.toAdd (φ g) = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkw with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  refine ⟨fun α β hαβ => ?_, fun m => ⟨γ ^ Multiplicative.toAdd m, by
    rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩⟩
  obtain ⟨n, rfl⟩ := hgen α
  obtain ⟨n', rfl⟩ := hgen β
  rw [map_zpow, map_zpow] at hαβ
  have h := congrArg Multiplicative.toAdd hαβ
  rw [toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul] at h
  have hnn : n = n' := by
    rcases hu with hu | hu <;> rw [hu] at h <;> linarith
  rw [hnn]

/-- A homeomorphism carries a conjugated loop `λ ℓ λ⁻¹` to the conjugated image loop. -/
private theorem mapOfEq_conj_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : X ≃ₜ Y) {x y : X} (lam : Path x y) (ℓ : Path y y) {x₀ x₁ : Y} (q : Path x₀ x₁)
    (c : Path x₁ x₁) (h0 : Φ x = x₀) (h1 : Φ y = x₁) (hq : ∀ t, Φ (lam t) = q t)
    (hc : ∀ t, Φ (ℓ t) = c t) :
    FundamentalGroup.mapOfEq ⟨Φ, Φ.continuous⟩ h0
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lam.trans (ℓ.trans lam.symm)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.trans (c.trans q.symm))) := by
  subst h0
  subst h1
  have hq' : lam.map Φ.continuous = q := Path.ext (funext hq)
  have hc' : ℓ.map Φ.continuous = c := Path.ext (funext hc)
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  change Path.Homotopic.Quotient.mk ((lam.trans (ℓ.trans lam.symm)).map Φ.continuous) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, hq', hc']

/-- A chart of a disc `D` centred at the only point `p` of `D` outside `U` identifies the punctured
disc `D ∩ U` with the punctured plane. -/
private def puncturedChartHomeo {X : TopCat.{0}} (U D : Opens X) (p : X) (hp : p ∈ D)
    (χ : D ≃ₜ (Fin 2 → ℝ)) (hχ : χ ⟨p, hp⟩ = 0) (hpU : p ∉ U)
    (hU : ∀ y : X, y ∈ D → y ∉ U → y = p) :
    TopCat.Sheaf.Parabolic.puncturedDiscOpen U D ≃ₜ {v : Fin 2 → ℝ // v ≠ 0} where
  toFun u := ⟨χ ⟨u.1.1, u.2⟩, fun h => hpU (by
      have h' : (⟨u.1.1, u.2⟩ : D) = ⟨p, hp⟩ := χ.injective (h.trans hχ.symm)
      have h'' : u.1.1 = p := congrArg Subtype.val h'
      rw [← h'']
      exact u.1.2)⟩
  invFun v := ⟨⟨(χ.symm v.1).1, by
      by_contra h
      apply v.2
      have h' : χ.symm v.1 = ⟨p, hp⟩ := Subtype.ext (hU _ (χ.symm v.1).2 h)
      have h'' := congrArg χ h'
      rwa [Homeomorph.apply_symm_apply, hχ] at h''⟩, (χ.symm v.1).2⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    change (χ.symm (χ ⟨u.1.1, u.2⟩)).1 = u.1.1
    rw [Homeomorph.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change χ ⟨(χ.symm v.1).1, (χ.symm v.1).2⟩ = v.1
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
  continuous_toFun :=
    (χ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp (χ.symm.continuous.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _

/-- The punctured plane in the real coordinates `(Im w, Re w)`. -/
private def puncturedPlaneCoords : {v : Fin 2 → ℝ // v ≠ 0} ≃ₜ PuncturedPlaneCyclic.Plane :=
  planeCoords.symm.subtype (fun v => by
    change v ≠ 0 ↔ planeCoords.symm v ≠ 0
    rw [not_iff_not]
    constructor
    · rintro rfl
      rw [Homeomorph.symm_apply_eq, planeCoords_map_zero]
    · intro h
      rw [← planeCoords.apply_symm_apply v, h, planeCoords_map_zero])

/-- The punctured chart discs `Dᵢ ∩ B°`. -/
private abbrev nativePuncturedDisc (i : Fin 3) : Opens regularOpen :=
  TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeDisc i)

private theorem nativePoints_notMem (i : Fin 3) : nativePoints i ∉ regularOpen :=
  (nativePuncturedBaseData.2.2 (nativePoints i)).2 ⟨i, rfl⟩

private theorem eq_nativePoints_of_mem (i : Fin 3) (y : CompactBase) (hy : y ∈ nativeDisc i)
    (hyU : y ∉ regularOpen) : y = nativePoints i := by
  obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hyU
  by_cases hij : i = j
  · rw [hij]; rfl
  · have hmem : nativePoints j ∈ nativeDisc i ⊓ nativeDisc j := ⟨hy, nativePoints_mem j⟩
    rw [(nativeDisc_disjoint hij).eq_bot] at hmem
    exact absurd hmem (by simp)

/-- `Dᵢ ∩ B°` is homeomorphic to the punctured plane. -/
private def nativePuncturedDiscHomeo (i : Fin 3) :
    nativePuncturedDisc i ≃ₜ PuncturedPlaneCyclic.Plane :=
  (puncturedChartHomeo regularOpen (nativeDisc i) (nativePoints i) (nativePoints_mem i)
    (nativeChart i) (nativeChart_point i) (nativePoints_notMem i)
    (eq_nativePoints_of_mem i)).trans puncturedPlaneCoords

/-- The displacement from the `i`-th puncture used for winding numbers: `1/w`, `w`, `w - 1`. -/
private def peripheralShift : Fin 3 → ℂ → ℂ := ![fun w => w⁻¹, fun w => w, fun w => w - 1]

private theorem peripheralShift_ne (i : Fin 3) (w : TwicePuncturedPlane) :
    peripheralShift i w.1 ≠ 0 := by
  fin_cases i
  · exact inv_ne_zero w.2.1
  · exact w.2.1
  · exact sub_ne_zero.2 w.2.2

private theorem continuous_peripheralShift (i : Fin 3) :
    Continuous (fun w : TwicePuncturedPlane => peripheralShift i w.1) := by
  fin_cases i
  · exact continuous_subtype_val.inv₀ (fun w => w.2.1)
  · exact continuous_subtype_val
  · exact continuous_subtype_val.sub continuous_const

/-- The winding map `Dᵢ ∩ B° → ℂ ∖ {0}` about the `i`-th puncture. -/
private def peripheralWinding (i : Fin 3) : C(nativePuncturedDisc i, {z : ℂ // z ≠ 0}) :=
  ⟨fun u => ⟨peripheralShift i (nativeFiniteCoordinate u.1).1, peripheralShift_ne i _⟩,
    ((continuous_peripheralShift i).comp
      (nativeFiniteCoordinate.continuous.comp continuous_subtype_val)).subtype_mk _⟩

/-- A positive peripheral circle about the `i`-th puncture inside the `i`-th chart disc, in the
coarse coordinate, with a path to it from the marked point whose based loop is `m(wᵢ)`. -/
private structure PeripheralWitness (i : Fin 3) where
  point : TwicePuncturedPlane
  path : Path (PeriodConvention.regularCoarseCoordinate (regularMk nativeMarkingBasepoint)) point
  loop : Path point point
  radius : ℝ
  radius_pos : 0 < radius
  loop_eq : ∀ t : unitInterval, peripheralShift i (loop t).1 =
    radius * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  loop_mem : ∀ t : unitInterval, (loop t).1 ∈ planarDisc i
  marking : (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
      PeriodConvention.regularCoarseCoordinate.continuous⟩ (regularMk nativeMarkingBasepoint)
      (nativeTraversalMarking.val (AddEquiv.Parabolic.punctureLoop i))).unop =
    Path.Homotopic.Quotient.mk ((path.trans loop).trans path.symm)

private theorem norm_exp_two_pi_I_mul (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_neg_two_pi_I_mul (t : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * t)‖ = 1 := by
  rw [show (-2 * Real.pi * Complex.I * t : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem nonempty_peripheralWitness (i : Fin 3) : Nonempty (PeripheralWitness i) := by
  obtain ⟨-, -, -, h1, h2, h0⟩ := nativeTraversalMarking.property
  fin_cases i
  · obtain ⟨r, hr, x', -, q, c, hc, hm⟩ := h0
    have hr0 : 0 < r := by linarith
    refine ⟨⟨x', q, c, r⁻¹, inv_pos.2 hr0, fun t => ?_, fun t => ?_, ?_⟩⟩
    · change (c t).1⁻¹ = _
      rw [hc t, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv]
      ring_nf
    · change (c t).1 ∈ cuspExterior
      rw [cuspExterior_iff]
      by_contra hcon
      push Not at hcon
      have hn : ‖(c t).1‖ = r := by
        rw [hc t, norm_mul, norm_exp_neg_two_pi_I_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, mul_one]
      have hsq : ‖(c t).1‖ ^ 2 = (c t).1.re ^ 2 + (c t).1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have him := abs_le.mp hcon.1
      have hre := abs_le.mp hcon.2
      nlinarith
    · change (RiemannSurface.traversalMap _ _
        (nativeTraversalMarking.val ((FreeGroup.of 0 * FreeGroup.of 1)⁻¹))).unop = _
      rw [map_inv, map_mul]
      exact hm
  · obtain ⟨r, hr0, hr, x', -, q, c, hc, hm⟩ := h1
    refine ⟨⟨x', q, c, r, hr0, fun t => ?_, fun t => ?_, hm⟩⟩
    · change (c t).1 = _
      rw [hc t, zero_add]
    · change ‖planeCoords ((c t).1 - 0)‖ < 1 / 2
      calc ‖planeCoords ((c t).1 - 0)‖ ≤ ‖(c t).1 - 0‖ := planeCoords_norm_le _
        _ = r := by
          rw [hc t, zero_add, sub_zero, norm_mul, norm_exp_two_pi_I_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, mul_one]
        _ < 1 / 2 := hr
  · obtain ⟨r, hr0, hr, x', -, q, c, hc, hm⟩ := h2
    refine ⟨⟨x', q, c, r, hr0, fun t => ?_, fun t => ?_, hm⟩⟩
    · change (c t).1 - 1 = _
      rw [hc t, add_sub_cancel_left]
    · change ‖planeCoords ((c t).1 - 1)‖ < 1 / 2
      calc ‖planeCoords ((c t).1 - 1)‖ ≤ ‖(c t).1 - 1‖ := planeCoords_norm_le _
        _ = r := by
          rw [hc t, add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, mul_one]
        _ < 1 / 2 := hr

/-- The chosen peripheral witness at the `i`-th puncture. -/
private def peripheralWitness (i : Fin 3) : PeripheralWitness i :=
  Classical.choice (nonempty_peripheralWitness i)

private theorem peripheralWitness_mem (i : Fin 3) (t : unitInterval) :
    nativeFiniteCoordinate.symm ((peripheralWitness i).loop t) ∈ nativePuncturedDisc i := by
  change (nativeFiniteCoordinate.symm _).val ∈ nativeDisc i
  rw [mem_nativeDisc_regular, Homeomorph.apply_symm_apply]
  exact (peripheralWitness i).loop_mem t

/-- The annulus point `yᵢ ∈ Dᵢ ∩ B°`. -/
private def peripheralPoint (i : Fin 3) : nativePuncturedDisc i :=
  ⟨nativeFiniteCoordinate.symm (peripheralWitness i).point, by
    have := peripheralWitness_mem i 0
    rwa [(peripheralWitness i).loop.source] at this⟩

/-- The peripheral circle in `Dᵢ ∩ B°`. -/
private def peripheralLoop (i : Fin 3) : Path (peripheralPoint i) (peripheralPoint i) where
  toFun t := ⟨nativeFiniteCoordinate.symm ((peripheralWitness i).loop t), peripheralWitness_mem i t⟩
  continuous_toFun :=
    (nativeFiniteCoordinate.symm.continuous.comp (peripheralWitness i).loop.continuous).subtype_mk _
  source' := Subtype.ext (by simp [peripheralPoint])
  target' := Subtype.ext (by simp [peripheralPoint])

private theorem nativeFiniteCoordinate_basepoint :
    nativeFiniteCoordinate (regularMkOpen nativeMarkingBasepoint) =
      PeriodConvention.regularCoarseCoordinate (regularMk nativeMarkingBasepoint) := by
  change PeriodConvention.regularCoarseCoordinate
    (regularBaseHomeo.symm (regularBaseHomeo (regularMk nativeMarkingBasepoint))) = _
  rw [Homeomorph.symm_apply_apply]

/-- The path `λᵢ` from the marked point `x` to the annulus point `yᵢ`. -/
private def peripheralPath (i : Fin 3) :
    Path (regularMkOpen nativeMarkingBasepoint) (peripheralPoint i).1 :=
  ((peripheralWitness i).path.map nativeFiniteCoordinate.symm.continuous).cast
    (by rw [← nativeFiniteCoordinate_basepoint, Homeomorph.symm_apply_apply]) rfl

/-- The winding number about the `i`-th puncture on `π₁(Dᵢ ∩ B°, yᵢ)`. -/
private def peripheralWindingHom (i : Fin 3) :
    FundamentalGroup (nativePuncturedDisc i) (peripheralPoint i) →* Multiplicative ℤ :=
  RiemannSurface.PuncturedDisc.windingHom (peripheralWinding i) (peripheralPoint i)
    (Real.log (peripheralWitness i).radius) (by
      change Complex.exp _ = peripheralShift i
        (nativeFiniteCoordinate (nativeFiniteCoordinate.symm (peripheralWitness i).point)).1
      rw [Homeomorph.apply_symm_apply, ← (peripheralWitness i).loop.source,
        (peripheralWitness i).loop_eq 0, ← Complex.ofReal_exp,
        Real.exp_log (peripheralWitness i).radius_pos]
      simp)

private theorem peripheralWindingHom_loop (i : Fin 3) :
    peripheralWindingHom i (Path.Homotopic.Quotient.mk (peripheralLoop i)) =
      Multiplicative.ofAdd 1 := by
  refine RiemannSurface.PuncturedDisc.windingHom_mk _ _ _ _ _
    (RiemannSurface.PuncturedDisc.cPath
      (fun t => ((Real.log (peripheralWitness i).radius : ℝ) : ℂ) +
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) (by fun_prop) (by simp) (by simp))
    fun t => ?_
  change Complex.exp (((Real.log (peripheralWitness i).radius : ℝ) : ℂ) +
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
    peripheralShift i (nativeFiniteCoordinate
      (nativeFiniteCoordinate.symm ((peripheralWitness i).loop t))).1
  rw [Homeomorph.apply_symm_apply, (peripheralWitness i).loop_eq t,
    RiemannSurface.PuncturedDisc.exp_log_real (peripheralWitness i).radius_pos]
  push_cast
  ring_nf

/-- The punctured-disc coordinate `cᵢ : π₁(Dᵢ ∩ B°, yᵢ) ≃ ℤ`, minus the winding number. -/
private def peripheralCoordinate (i : Fin 3) :
    FundamentalGroup (nativePuncturedDisc i) (peripheralPoint i) ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective (peripheralWindingHom i)
    (bijective_of_zpowers_eq_top _
      (exists_zpowers_eq_top_of_homeomorph (nativePuncturedDiscHomeo i) _) _
      (peripheralWindingHom_loop i))).trans (MulEquiv.inv (Multiplicative ℤ))

private theorem peripheralCoordinate_symm_one (i : Fin 3) :
    (peripheralCoordinate i).symm (Multiplicative.ofAdd 1) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (peripheralLoop i)))⁻¹ := by
  rw [MulEquiv.symm_apply_eq]
  change _ = (peripheralWindingHom i _⁻¹)⁻¹
  rw [map_inv, inv_inv]
  exact (peripheralWindingHom_loop i).symm

private theorem peripheral_marking (i : Fin 3) :
    nativeFundamentalMarking ((FundamentalGroup.fundamentalGroupMulEquivOfPath (peripheralPath i)).symm
      (FundamentalGroup.map (TopCat.Sheaf.Parabolic.puncturedDiscInclusion regularOpen (nativeDisc i))
        (peripheralPoint i) ((peripheralCoordinate i).symm (Multiplicative.ofAdd 1)))) =
      AddEquiv.Parabolic.punctureLoop i := by
  set W := peripheralWitness i
  rw [peripheralCoordinate_symm_one, map_inv]
  change nativeFundamentalMarking (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((peripheralPath i).trans ((((peripheralLoop i).map continuous_subtype_val).symm).trans
        (peripheralPath i).symm)))) = _
  rw [← MulEquiv.eq_symm_apply]
  apply (FundamentalGroup.mulEquivOfHomeomorph nativeFiniteCoordinate
    nativeFiniteCoordinate_basepoint).injective
  have hsymm : nativeFundamentalMarking.symm (AddEquiv.Parabolic.punctureLoop i) =
      FundamentalGroup.mulEquivOfHomeomorph (x := regularMk nativeMarkingBasepoint)
        (y := regularMkOpen nativeMarkingBasepoint) regularBaseHomeo rfl
        ((nativeTraversalMarking.val (AddEquiv.Parabolic.punctureLoop i)).unop)⁻¹ := rfl
  rw [hsymm, FundamentalGroup.mulEquivOfHomeomorph_apply, FundamentalGroup.mulEquivOfHomeomorph_apply,
    FundamentalGroup.mulEquivOfHomeomorph_apply (x := regularMk nativeMarkingBasepoint)
      (y := regularMkOpen nativeMarkingBasepoint) regularBaseHomeo rfl,
    mapOfEq_conj_loop nativeFiniteCoordinate (peripheralPath i) _ W.path W.loop.symm _
      (Homeomorph.apply_symm_apply _ _) (fun t => Homeomorph.apply_symm_apply _ _)
      (fun t => Homeomorph.apply_symm_apply _ _),
    FundamentalGroup.mapOfEq_comp (⟨regularBaseHomeo, regularBaseHomeo.continuous⟩ :
      C(regularBase, regularOpen)) ⟨nativeFiniteCoordinate, nativeFiniteCoordinate.continuous⟩
      (x := regularMk nativeMarkingBasepoint) (y := regularMkOpen nativeMarkingBasepoint) rfl
      nativeFiniteCoordinate_basepoint]
  have hcomp : (⟨nativeFiniteCoordinate, nativeFiniteCoordinate.continuous⟩ :
      C(regularOpen, TwicePuncturedPlane)).comp ⟨regularBaseHomeo, regularBaseHomeo.continuous⟩ =
      ⟨PeriodConvention.regularCoarseCoordinate, PeriodConvention.regularCoarseCoordinate.continuous⟩ := by
    ext u
    change (PeriodConvention.regularCoarseCoordinate (regularBaseHomeo.symm (regularBaseHomeo u)) : ℂ) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [FundamentalGroup.mapOfEq_congr hcomp _ rfl, ← FundamentalGroup.map_eq_mapOfEq, map_inv]
  change _ = (RiemannSurface.traversalMap ⟨PeriodConvention.regularCoarseCoordinate,
      PeriodConvention.regularCoarseCoordinate.continuous⟩ (regularMk nativeMarkingBasepoint)
      (nativeTraversalMarking.val (AddEquiv.Parabolic.punctureLoop i))).unop⁻¹
  rw [W.marking]
  change _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((W.path.trans W.loop).trans W.path.symm).symm)
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]

/-- The three-puncture marking of the regular open `B° = B ∖ {cusp, p₁, p₂}` at `x = r(z)`: the
sphere homeomorphism of `B`, the cusp and the two cone points, their chart discs, the annulus points
`yᵢ` on the marked peripheral circles with the transported marked paths `λᵢ`, the punctured-disc
coordinates `cᵢ` (minus the winding number) and the ordinary-group marking `κ`
(textbook P018f, P018g). -/
def nativeThreePunctureMarking :
    {D : TopCat.Sheaf.Parabolic.ThreePunctureMarking regularOpen
        (regularMkOpen nativeMarkingBasepoint) //
      D.fundamentalMarking = nativeFundamentalMarking ∧
      ∀ i : Fin 3, D.points i = (![cuspPoint, FinitePoint.Charts.basePoint 0,
        FinitePoint.Charts.basePoint 1] : Fin 3 → CompactBase) i} :=
  ⟨{ sphere := nativePuncturedBaseData.1
     points := nativePoints
     points_injective := nativePuncturedBaseData.2.1
     complement := nativePuncturedBaseData.2.2
     disc := nativeDisc
     point_mem := nativePoints_mem
     disjoint := nativeDisc_disjoint
     chart := nativeChart
     chart_point := nativeChart_point
     annulusPoint := peripheralPoint
     paths := peripheralPath
     peripheralCoordinate := peripheralCoordinate
     fundamentalMarking := nativeFundamentalMarking
     peripheral_marking := peripheral_marking }, rfl, fun _ => rfl⟩

/-! ### The covering monodromy of the universal regular cover (textbook P018h) -/

attribute [local instance] RiemannSurface.prependAction in
/-- The deck monodromy of the universal regular cover at the base lift is the ordinary-group
marking `κ`, equation (18h). -/
theorem nativeParabolicMonodromy_eq :
    TopCat.Sheaf.Parabolic.coverLoopMonodromy regularOpen nativeParabolicProjection
      nativeParabolicCovering nativeParabolicBasepoint =
    nativeThreePunctureMarking.val.fundamentalMarking.toMonoidHom := by
  let _ := PeriodConvention.regularBaseAtlas.charts
  have : ConnectedSpace regularBase :=
    isQuotientCoveringMap_regularMk.surjective.connectedSpace
      isQuotientCoveringMap_regularMk.continuous
  have h₀ := RiemannSurface.isQuotientCoveringMap_pathCoverProjection
    (regularMk nativeMarkingBasepoint)
  have hF := isQuotientCoveringMap_of_mulEquiv h₀ nativeTraversalMarking.val (fun _ _ => rfl)
  let H := FundamentalGroup.mulEquivOfHomeomorph (x := regularMk nativeMarkingBasepoint)
    (y := regularMkOpen nativeMarkingBasepoint) regularBaseHomeo rfl
  apply MonoidHom.ext
  intro lam
  obtain ⟨γ, rfl⟩ := H.surjective lam
  have hR : nativeThreePunctureMarking.val.fundamentalMarking.toMonoidHom (H γ) =
      (nativeTraversalMarking.val.symm (MulOpposite.op γ))⁻¹ := by
    change nativeTraversalMarking.val.symm (MulEquiv.inv' _ (H.symm (H γ))) = _
    rw [MulEquiv.symm_apply_apply, ← map_inv]
    rfl
  have hH : H γ = (FundamentalGroup.map ⟨regularBaseHomeo, regularBaseHomeo.continuous⟩
      (regularMk nativeMarkingBasepoint) γ :
        FundamentalGroup regularOpen (regularMkOpen nativeMarkingBasepoint)) :=
    (FundamentalGroup.mulEquivOfHomeomorph_apply _ _ γ).trans
      (FundamentalGroup.map_eq_mapOfEq _ _ γ).symm
  have hdeck : (hF.fundamentalGroupToMulOpposite
      (⟨nativeParabolicBasepoint, rfl⟩ : RiemannSurface.pathCoverProjection
        (regularMk nativeMarkingBasepoint) ⁻¹' {regularMk nativeMarkingBasepoint}) γ).unop =
      nativeTraversalMarking.val.symm (MulOpposite.op γ) := by
    apply hF.isCancelSMul.right_cancel _ _ nativeParabolicBasepoint
    rw [hF.unop_fundamentalGroupToMulOpposite_smul]
    erw [RiemannSurface.pathCover_monodromy_base]
    change _ = (⟨regularMk nativeMarkingBasepoint,
      (nativeTraversalMarking.val (nativeTraversalMarking.val.symm (MulOpposite.op γ))).unop.trans
        (Path.Homotopic.Quotient.refl _)⟩ : NativeParabolicCover)
    rw [MulEquiv.apply_symm_apply, MulOpposite.unop_op, Path.Homotopic.Quotient.trans_refl]
  refine Eq.trans ?_ hR.symm
  rw [hH]
  have hL := PrincipalCoverLocalSystem.deckMonodromyHom_homeomorph_comp hF regularBaseHomeo
    (⟨nativeParabolicBasepoint, rfl⟩ : RiemannSurface.pathCoverProjection
        (regularMk nativeMarkingBasepoint) ⁻¹' {regularMk nativeMarkingBasepoint}) γ
  change PrincipalCoverLocalSystem.deckMonodromyHom nativeParabolicCovering _ _ = _
  erw [hL]
  change ((hF.fundamentalGroupToMulOpposite _ γ).unop)⁻¹ = _
  rw [hdeck]

/-! ### The coefficient action through the endpoints (textbook P018i) -/

/-- The free group acts on `Hⁿ⁺¹(T⁴; ℤ)` through the endpoint homomorphism, equation (18i). -/
theorem nativeParabolicCoefficientAction_eq
    (n : ℕ) (g : FreeGroup (Fin 2)) (v : TorusCohomology (n + 1)) :
    g • v = nativeParabolicEndpoint g • v :=
  rfl

/-! ### The coefficient-sheaf isomorphism on the universal regular cover (textbook P018j, P018k) -/

/-- The comparison data of `Rⁿ⁺¹ f_* ℤ|_{B°}` with the local system of `p : E → U`, pulled back
from the regular comparison data along the based intermediate covering `q : E → ℍ°`. -/
def nativeParabolicComparisonData (n : ℕ) :
    PrincipalCoverLocalSystem.StalkComparisonData (M := TorusCohomology (n + 1))
      nativeParabolicProjection nativeParabolicCovering (RegularSheaf 0 n) :=
  PrincipalCoverLocalSystem.StalkComparisonData.pullback nativeParabolicProjection
    nativeParabolicCovering regularMkOpen isQuotientCoveringMap_regularMkOpen nativeParabolicEndpoint
    ⟨PeriodConvention.regularIntermediate nativeMarkingBasepoint,
      (PeriodConvention.three_covers nativeMarkingBasepoint).2.2.2.2.1.continuous⟩
    nativeIntermediate_over nativeIntermediate_equivariant (RegularSheaf 0 n)
    (regularComparisonData 0 n)

/-- Every pulled-back stalk comparison is an isomorphism: it is the regular one at `q(v)`. -/
private theorem nativeParabolicComparisonData_stalkMap_isIso (n : ℕ) (v : NativeParabolicCover) :
    IsIso ((nativeParabolicComparisonData n).stalkMap v) := by
  change IsIso (eqToHom _ ≫ stalkMap 0 n (PeriodConvention.regularIntermediate nativeMarkingBasepoint v))
  have := stalkMap_isIso 0 n (PeriodConvention.regularIntermediate nativeMarkingBasepoint v)
  infer_instance

/-- The coefficient-sheaf isomorphism `ε : Rⁿ⁺¹ f_* ℤ|_{B°} ≅ L_F(Hⁿ⁺¹(T⁴; ℤ), p)`, equation
(18k). -/
def nativeParabolicSheafIso (n : ℕ) :
    RegularSheaf 0 n ≅ PrincipalCoverLocalSystem.sheaf
      (M := TorusCohomology (n + 1)) nativeParabolicProjection nativeParabolicCovering :=
  haveI := nativeParabolicComparisonData_stalkMap_isIso n
  haveI := (nativeParabolicComparisonData n).hom_isIso
  asIso (nativeParabolicComparisonData n).hom

/-! ### Stalk and restriction compatibility of the coefficient-sheaf isomorphism (textbook P018l, P018m) -/

/-- Evaluation at `v` of the stalk of `ε` at `p(v)` is the regular stalk comparison at `q(v)`,
equation (18l). -/
theorem nativeParabolicSheafIso_stalk (n : ℕ) (v : NativeParabolicCover) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (nativeParabolicProjection v)).map
      (nativeParabolicSheafIso n).hom.hom ≫
      PrincipalCoverLocalSystem.stalkEvaluation (M := TorusCohomology (n + 1))
        nativeParabolicProjection nativeParabolicCovering v =
    eqToHom (congrArg (fun y => (RegularSheaf 0 n).presheaf.stalk y)
      (congrFun nativeIntermediate_over v).symm) ≫
      stalkMap 0 n (PeriodConvention.regularIntermediate nativeMarkingBasepoint v) :=
  (nativeParabolicComparisonData n).stalkFunctorMap_comp_stalkEvaluation v

/-- The coefficient-sheaf isomorphism commutes with restriction, equation (18m). -/
theorem nativeParabolicSheafIso_restrict
    (n : ℕ) (V W : Opens regularOpen) (hWV : W ≤ V) :
    (RegularSheaf 0 n).presheaf.map (homOfLE hWV).op ≫
      (nativeParabolicSheafIso n).hom.hom.app (op W) =
    (nativeParabolicSheafIso n).hom.hom.app (op V) ≫
      (PrincipalCoverLocalSystem.sheaf (M := TorusCohomology (n + 1))
        nativeParabolicProjection nativeParabolicCovering).presheaf.map (homOfLE hWV).op :=
  (nativeParabolicSheafIso n).hom.hom.naturality (homOfLE hWV).op

/-- The three punctures of the marking are the cusp and the two cone points, in this order. -/
theorem nativeParabolicPuncturePoints (i : Fin 3) :
    nativeThreePunctureMarking.val.points i = (![cuspPoint, FinitePoint.Charts.basePoint 0,
      FinitePoint.Charts.basePoint 1] : Fin 3 → CompactBase) i :=
  nativeThreePunctureMarking.property.2 i

/-! ### Sections over the punctured chart discs (textbook P018n) -/

/-- The punctured chart disc `Aᵢ = Dᵢ ∩ B°`. -/
def nativePunctureOpen (i : Fin 3) : Opens regularOpen :=
  TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeThreePunctureMarking.val.disc i)

/-- The subgroup `ker(A(aᵢ) - 1)` of `Hⁿ⁺¹(T⁴; ℤ)` fixed by the peripheral element `aᵢ`. -/
def nativePunctureFixed (n : ℕ) (i : Fin 3) : AddSubgroup (TorusCohomology (n + 1)) :=
  (AddEquiv.Parabolic.difference ((DistribMulAction.toAddAut Γ (TorusCohomology (n + 1)))
    ((![a₀, a₁, a₂] : Fin 3 → Γ) i)).toAdd).ker

/-- The lift `vᵢ` of the marked path `λᵢ` starting at the base lift `e₀`. -/
def nativePunctureLift (i : Fin 3) :
    {v : NativeParabolicCover // nativeParabolicProjection v =
      (nativeThreePunctureMarking.val.annulusPoint i).val} :=
  ⟨(nativeParabolicCovering.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (nativeThreePunctureMarking.val.paths i))
      ⟨nativeParabolicBasepoint, rfl⟩).1,
    (nativeParabolicCovering.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (nativeThreePunctureMarking.val.paths i))
      ⟨nativeParabolicBasepoint, rfl⟩).2⟩

private theorem mem_nativePunctureFixed (n : ℕ) (i : Fin 3) (m : TorusCohomology (n + 1)) :
    m ∈ nativePunctureFixed n i ↔ AddEquiv.Parabolic.punctureLoop i • m = m := by
  rw [nativeParabolicCoefficientAction_eq, nativeParabolicEndpoint_puncture]
  change (AddEquiv.Parabolic.difference _) m = 0 ↔ _
  change _ - m = 0 ↔ _
  rw [sub_eq_zero]
  rfl

/-- A homomorphism to `ℤ` taking `γ` to `1` and bijective makes `γ` a generator. -/
private theorem zpowers_eq_top_of_bijective {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Bijective φ) (γ : G) (hγ : φ γ = Multiplicative.ofAdd 1) :
    Subgroup.zpowers γ = ⊤ := by
  refine eq_top_iff.mpr fun α _ => Subgroup.mem_zpowers_iff.mpr
    ⟨Multiplicative.toAdd (φ α), hφ.1 ?_⟩
  rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

private theorem zpowers_peripheralLoop (i : Fin 3) :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (peripheralLoop i))) =
      ⊤ :=
  zpowers_eq_top_of_bijective _ (bijective_of_zpowers_eq_top _
      (exists_zpowers_eq_top_of_homeomorph (nativePuncturedDiscHomeo i) _) _
      (peripheralWindingHom_loop i)) _ (peripheralWindingHom_loop i)

/-- The marking `κ` takes the conjugated peripheral circle `λᵢ γᵢ λᵢ⁻¹` to `wᵢ⁻¹`. -/
private theorem nativeFundamentalMarking_peripheralLoop (i : Fin 3) :
    nativeFundamentalMarking (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((peripheralPath i).trans (((peripheralLoop i).map continuous_subtype_val).trans
        (peripheralPath i).symm)))) = (AddEquiv.Parabolic.punctureLoop i)⁻¹ := by
  have h := peripheral_marking i
  rw [peripheralCoordinate_symm_one] at h
  change nativeFundamentalMarking ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (peripheralPath i)).symm ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((peripheralLoop i).map continuous_subtype_val)) :
        FundamentalGroup regularOpen (peripheralPoint i).1)⁻¹)) = _ at h
  rw [map_inv, map_inv] at h
  rw [← h, inv_inv]
  rfl

/-- If an open `U` has cyclic fundamental group at `y` generated by `γ`, and `v` is the lift of a
path `σ` from `x` to `y` starting at `e₀`, then the local deck monodromy of `U` at `v` has image
generated by the deck monodromy at `e₀` of the conjugated loop `σ γ σ⁻¹`. -/
private theorem localDeckMonodromy_range_of_conj {E X G : Type} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    {U : Opens X} {x : X} (e₀ : p ⁻¹' {x}) (v : E) (hvU : p v ∈ U) (σ : Path x (p v))
    (γ : Path (⟨p v, hvU⟩ : U) ⟨p v, hvU⟩)
    (hγ : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤)
    (hv : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk σ) e₀ = ⟨v, rfl⟩) :
    (PrincipalCoverLocalSystem.localDeckMonodromyHom hp (⟨v, hvU⟩ : PrincipalCoverLocalSystem.LiftedOpen p U)).range =
      Subgroup.zpowers (PrincipalCoverLocalSystem.deckMonodromyHom hp e₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (σ.trans ((γ.map continuous_subtype_val).trans σ.symm))))) := by
  refine (MonoidHom.range_eq_map _).trans ((congrArg (Subgroup.map _) hγ.symm).trans
    ((MonoidHom.map_zpowers _ _).trans ?_))
  congr 1
  have hassoc : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (σ.trans ((γ.map continuous_subtype_val).trans σ.symm))) : FundamentalGroup X x) =
      ((Path.Homotopic.Quotient.mk σ).trans
        (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))).trans
          (Path.Homotopic.Quotient.mk σ).symm := by
    rw [Path.Homotopic.Quotient.trans_assoc]
    rfl
  rw [hassoc]
  change ((hp.fundamentalGroupToMulOpposite ⟨v, rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)))).unop)⁻¹ =
    ((hp.fundamentalGroupToMulOpposite e₀
      (((Path.Homotopic.Quotient.mk σ).trans
        (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))).trans
          (Path.Homotopic.Quotient.mk σ).symm)).unop)⁻¹
  rw [RiemannSurface.PuncturedDisc.deck_conj, hv]

/-- The local deck monodromy of `Aᵢ` at the lift `vᵢ` has image generated by `wᵢ`. -/
private theorem nativePuncture_localDeckMonodromy_range (i : Fin 3) :
    (PrincipalCoverLocalSystem.localDeckMonodromyHom nativeParabolicCovering
      (⟨(nativePunctureLift i).1, by
        rw [(nativePunctureLift i).2]
        exact (nativeThreePunctureMarking.val.annulusPoint i).2⟩ :
        PrincipalCoverLocalSystem.LiftedOpen nativeParabolicProjection (nativePunctureOpen i))).range =
      Subgroup.zpowers (AddEquiv.Parabolic.punctureLoop i) := by
  have h := localDeckMonodromy_range_of_conj nativeParabolicCovering
    (⟨nativeParabolicBasepoint, rfl⟩ : nativeParabolicProjection ⁻¹'
      {nativeParabolicProjection nativeParabolicBasepoint})
    (nativePunctureLift i).1 (by
        rw [(nativePunctureLift i).2]
        exact (nativeThreePunctureMarking.val.annulusPoint i).2)
    ((nativeThreePunctureMarking.val.paths i).cast rfl (nativePunctureLift i).2)
    ((peripheralLoop i).cast (Subtype.ext (nativePunctureLift i).2)
      (Subtype.ext (nativePunctureLift i).2))
    (by
      have hcast : ∀ {Y : Type} [TopologicalSpace Y] {y y' : Y} (h : y' = y) (γ : Path y y),
          Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤ →
          Subgroup.zpowers (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (γ.cast h h))) = ⊤ := by
        intro Y _ y y' h γ hγ
        subst h
        exact hγ
      exact hcast _ _ (zpowers_peripheralLoop i))
    (Subtype.ext (by
      change _ = (nativePunctureLift i).1
      rfl))
  refine h.trans ?_
  change Subgroup.zpowers (TopCat.Sheaf.Parabolic.coverLoopMonodromy regularOpen
    nativeParabolicProjection nativeParabolicCovering nativeParabolicBasepoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((peripheralPath i).trans
        (((peripheralLoop i).map continuous_subtype_val).trans (peripheralPath i).symm))))) = _
  rw [nativeParabolicMonodromy_eq]
  change Subgroup.zpowers (nativeFundamentalMarking _) = _
  exact (congrArg Subgroup.zpowers (nativeFundamentalMarking_peripheralLoop i)).trans
    Subgroup.zpowers_inv

private theorem nativePunctureOpen_pathConnected (i : Fin 3) :
    PathConnectedSpace (nativePunctureOpen i) :=
  (nativePuncturedDiscHomeo i).symm.surjective.pathConnectedSpace
    (nativePuncturedDiscHomeo i).symm.continuous

private theorem locallyPathConnected_liftedOpen (V : Opens regularOpen) :
    LocallyPathConnectedSpace (PrincipalCoverLocalSystem.LiftedOpen nativeParabolicProjection V) := by
  let _ := (PeriodConvention.universalRegularAtlas (regularMk nativeMarkingBasepoint)).charts
  have : LocallyPathConnectedSpace NativeParabolicCover := ChartedSpace.locallyPathConnectedSpace ℂ _
  exact (V.isOpen.preimage nativeParabolicCovering.continuous).locallyPathConnectedSpace

/-- The lift `vᵢ` as a point over `Aᵢ`. -/
private def nativePunctureBase (i : Fin 3) :
    PrincipalCoverLocalSystem.LiftedOpen nativeParabolicProjection (nativePunctureOpen i) :=
  ⟨(nativePunctureLift i).val, by
    rw [(nativePunctureLift i).property]
    exact (nativeThreePunctureMarking.val.annulusPoint i).property⟩

/-- Over `Aᵢ` the component of `vᵢ` has stabilizer generated by `wᵢ`, and its deck translates
cover `p⁻¹(Aᵢ)`. -/
private def nativePunctureComponentData (i : Fin 3) :
    PrincipalCoverLocalSystem.CyclicComponentData nativeParabolicProjection nativeParabolicCovering
      (nativePunctureOpen i) (AddEquiv.Parabolic.punctureLoop i) :=
  haveI := locallyPathConnected_liftedOpen (nativePunctureOpen i)
  PrincipalCoverLocalSystem.CyclicComponentData.ofPathConnectedComponentStabilizer
    (nativePunctureOpen_pathConnected i) (nativePunctureBase i) fun g => by
      rw [PrincipalCoverLocalSystem.liftedAction_mem_connectedComponent_iff_inv_mem_localDeckMonodromy_range,
        nativePunctureBase, nativePuncture_localDeckMonodromy_range, Subgroup.inv_mem_iff,
        Subgroup.mem_zpowers_iff]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- The sections of `Rⁿ⁺¹ f_* ℤ|_{B°}` over an open `V` are the equivariant sections of the local
system of `p` over `V`, through `ε`. -/
private def nativeParabolicSheafIsoApp (n : ℕ) (V : Opens regularOpen) :
    (RegularSheaf 0 n).obj.obj (op V) ≃+
      PrincipalCoverLocalSystem.equivariantSections (M := TorusCohomology (n + 1))
        nativeParabolicProjection nativeParabolicCovering V :=
  (((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of regularOpen)).mapIso
    (nativeParabolicSheafIso n)).app (op V)).addCommGroupIsoToAddEquiv

private theorem nativeParabolicSheafIsoApp_apply (n : ℕ) (V : Opens regularOpen)
    (s : (RegularSheaf 0 n).obj.obj (op V)) :
    nativeParabolicSheafIsoApp n V s = (nativeParabolicSheafIso n).hom.hom.app (op V) s :=
  rfl

private theorem nativePunctureComponentData_base (i : Fin 3) :
    (nativePunctureComponentData i).base = nativePunctureBase i :=
  rfl

/-- Evaluation at the lift `vᵢ` identifies the sections over `Aᵢ` with the coefficients fixed by
`A(aᵢ)`, equation (18n1). -/
def nativeParabolicPunctureEvaluation (n : ℕ) (i : Fin 3) :
    {ν : (RegularSheaf 0 n).obj.obj (op (nativePunctureOpen i)) ≃+ nativePunctureFixed n i //
      ∀ s, (ν s).val =
        ((nativeParabolicSheafIso n).hom.hom.app (op (nativePunctureOpen i)) s).val
          ⟨(nativePunctureLift i).val, by
            rw [(nativePunctureLift i).property]
            exact (nativeThreePunctureMarking.val.annulusPoint i).property⟩} :=
  ⟨(nativeParabolicSheafIsoApp n (nativePunctureOpen i)).trans
    ((nativePunctureComponentData i).sectionsEquiv (nativePunctureFixed n i)
      (mem_nativePunctureFixed n i)), fun s => by
    change ((nativeParabolicSheafIsoApp n (nativePunctureOpen i) s).1
      (nativePunctureComponentData i).base) = _
    rw [nativeParabolicSheafIsoApp_apply, nativePunctureComponentData_base]
    rfl⟩

/-! ### Puncture stalks and the unit square (textbook P018n) -/

/-- The radial disc `‖χᵢ‖ < ρ` of the `i`-th chart. -/
def nativeRadialDisc (i : Fin 3) (ρ : ℝ) : Opens CompactBaseCat :=
  ⟨Subtype.val '' (nativeChart i ⁻¹' Metric.ball 0 ρ),
    (nativeDisc i).isOpen.isOpenMap_subtype_val _
      (Metric.isOpen_ball.preimage (nativeChart i).continuous)⟩

private theorem mem_nativeRadialDisc (i : Fin 3) (ρ : ℝ) (x : nativeDisc i) :
    x.val ∈ nativeRadialDisc i ρ ↔ ‖nativeChart i x‖ < ρ := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← Subtype.ext hyx]
    simpa [mem_ball_zero_iff] using hy
  · intro h
    exact ⟨x, by simpa [mem_ball_zero_iff] using h, rfl⟩

/-- The radial discs lie in the chart disc. -/
theorem nativeRadialDisc_le (i : Fin 3) (ρ : ℝ) :
    nativeRadialDisc i ρ ≤ nativeThreePunctureMarking.val.disc i := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- The radial discs of positive radius contain the puncture. -/
theorem nativeRadialDisc_point_mem (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    nativeThreePunctureMarking.val.points i ∈ nativeRadialDisc i ρ := by
  refine (mem_nativeRadialDisc i ρ ⟨_, nativePoints_mem i⟩).mpr ?_
  rw [nativeChart_point, norm_zero]
  exact hρ

private theorem nativeRadialDisc_cofinal (i : Fin 3) (V : Opens CompactBaseCat)
    (hV : nativePoints i ∈ V) : ∃ ρ, 0 < ρ ∧ nativeRadialDisc i ρ ≤ V := by
  let W : Set (Fin 2 → ℝ) := (nativeChart i).symm ⁻¹' (Subtype.val ⁻¹' (V : Set CompactBase))
  have hW : IsOpen W := (V.isOpen.preimage continuous_subtype_val).preimage
    (nativeChart i).symm.continuous
  have h0 : (0 : Fin 2 → ℝ) ∈ W := by
    change ((nativeChart i).symm 0).val ∈ V
    rw [← nativeChart_point i, Homeomorph.symm_apply_apply]
    exact hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyW : nativeChart i y ∈ W := hball hy
  change ((nativeChart i).symm (nativeChart i y)).val ∈ V at hyW
  rwa [Homeomorph.symm_apply_apply] at hyW

private theorem mem_nativeRadialDisc_regular (i : Fin 3) (ρ : ℝ) (u : regularOpen) :
    u.val ∈ nativeRadialDisc i ρ ↔
      ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ planarDisc i ∧
        ‖planarChart i ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ)‖ < ρ := by
  constructor
  · intro h
    have hD := nativeRadialDisc_le i ρ h
    refine ⟨(mem_nativeDisc_regular i u).mp hD, ?_⟩
    rw [← nativeChart_regular i u hD]
    exact (mem_nativeRadialDisc i ρ ⟨_, hD⟩).mp h
  · rintro ⟨hD, h⟩
    have hD' := (mem_nativeDisc_regular i u).mpr hD
    refine (mem_nativeRadialDisc i ρ ⟨_, hD'⟩).mpr ?_
    rwa [nativeChart_regular i u hD']

/-- The chart of the radial disc `‖χᵢ‖ < ρ` onto the plane. -/
private def nativeRadialChart (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    nativeRadialDisc i ρ ≃ₜ (Fin 2 → ℝ) :=
  ({ toFun := fun y => ⟨nativeChart i ⟨y.1, nativeRadialDisc_le i ρ y.2⟩, by
        rw [mem_ball_zero_iff]
        exact (mem_nativeRadialDisc i ρ ⟨y.1, nativeRadialDisc_le i ρ y.2⟩).mp y.2⟩
     invFun := fun v => ⟨((nativeChart i).symm v.1).1, by
        refine (mem_nativeRadialDisc i ρ _).mpr ?_
        rw [Homeomorph.apply_symm_apply]
        exact mem_ball_zero_iff.mp v.2⟩
     left_inv := fun y => by
        apply Subtype.ext
        change ((nativeChart i).symm (nativeChart i ⟨y.1, _⟩)).1 = y.1
        rw [Homeomorph.symm_apply_apply]
     right_inv := fun v => by
        apply Subtype.ext
        show nativeChart i ((nativeChart i).symm v.1) = v.1
        exact Homeomorph.apply_symm_apply _ _
     continuous_toFun := ((nativeChart i).continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _
     continuous_invFun := (continuous_subtype_val.comp ((nativeChart i).symm.continuous.comp
        continuous_subtype_val)).subtype_mk _ } :
      nativeRadialDisc i ρ ≃ₜ Metric.ball (0 : Fin 2 → ℝ) ρ).trans (ballHomeo ρ hρ)

private theorem nativeRadialChart_point (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    nativeRadialChart i ρ hρ ⟨nativePoints i, nativeRadialDisc_point_mem i ρ hρ⟩ = 0 := by
  change ballHomeo ρ hρ ⟨nativeChart i ⟨nativePoints i, _⟩, _⟩ = 0
  rw [ballHomeo_apply]
  change (ρ - ‖nativeChart i ⟨nativePoints i, nativePoints_mem i⟩‖)⁻¹ •
    nativeChart i ⟨nativePoints i, nativePoints_mem i⟩ = 0
  rw [nativeChart_point, smul_zero]

/-- The punctured radial disc `D_ρ ∩ B°` is homeomorphic to the punctured plane. -/
private def nativeRadialPuncturedHomeo (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ) ≃ₜ
      PuncturedPlaneCyclic.Plane :=
  (puncturedChartHomeo regularOpen (nativeRadialDisc i ρ) (nativePoints i)
    (nativeRadialDisc_point_mem i ρ hρ) (nativeRadialChart i ρ hρ) (nativeRadialChart_point i ρ hρ)
    (nativePoints_notMem i)
    (fun y hy hyU => eq_nativePoints_of_mem i y (nativeRadialDisc_le i ρ hy) hyU)).trans
    puncturedPlaneCoords

private theorem nativeRadialPunctured_pathConnected (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    PathConnectedSpace (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)) :=
  (nativeRadialPuncturedHomeo i ρ hρ).symm.surjective.pathConnectedSpace
    (nativeRadialPuncturedHomeo i ρ hρ).symm.continuous


private theorem coneFinite_norm (c w : ℂ) (hw : w ∈ coneSquare c) :
    ‖coneFinite c w‖ = ‖planeCoords (w - c)‖ / (1 / 2 - ‖planeCoords (w - c)‖) := by
  have hw' : ‖planeCoords (w - c)‖ < 1 / 2 := hw
  rw [coneFinite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_eq_div]

/-- A loop of the twice-punctured plane given by a formula. -/
private def twicePuncturedLoop (f : unitInterval → ℂ) (hf : Continuous f)
    (hmem : ∀ t, f t ≠ 0 ∧ f t ≠ 1) (h1 : f 1 = f 0) :
    Path (⟨f 0, hmem 0⟩ : TwicePuncturedPlane) ⟨f 0, hmem 0⟩ where
  toFun t := ⟨f t, hmem t⟩
  continuous_toFun := hf.subtype_mk _
  source' := rfl
  target' := Subtype.ext h1

/-- A circle about the `i`-th puncture inside the punctured radial disc `D_ρ ∩ B°`, in the coarse
coordinate, winding once in the shifted coordinate. -/
private structure RadialCircle (i : Fin 3) (ρ : ℝ) where
  point : TwicePuncturedPlane
  loop : Path point point
  radius : ℝ
  radius_pos : 0 < radius
  loop_eq : ∀ t : unitInterval, peripheralShift i (loop t).1 =
    radius * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  loop_mem : ∀ t : unitInterval, (loop t).1 ∈ planarDisc i ∧ ‖planarChart i (loop t).1‖ < ρ

private theorem continuous_circle (a r : ℂ) (s : ℝ) :
    Continuous fun t : unitInterval => a + r * Complex.exp (s * Real.pi * Complex.I * (t : ℝ)) := by
  fun_prop

private theorem cone_circle_mem (c₀ : ℂ) (hc₀ : c₀ = 0 ∨ c₀ = 1) (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ)
    (hw : ‖w - c₀‖ = ρ / (4 * (1 + ρ))) :
    (w ≠ 0 ∧ w ≠ 1) ∧ w ∈ coneSquare c₀ ∧ ‖coneFinite c₀ w‖ < ρ := by
  have hr0 : 0 < ρ / (4 * (1 + ρ)) := by positivity
  have hr1 : ρ / (4 * (1 + ρ)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hs : ‖planeCoords (w - c₀)‖ ≤ ρ / (4 * (1 + ρ)) := hw ▸ planeCoords_norm_le _
  have hsq : w ∈ coneSquare c₀ := by
    change ‖planeCoords (w - c₀)‖ < 1 / 2
    linarith
  refine ⟨?_, hsq, ?_⟩
  · rcases hc₀ with rfl | rfl
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, sub_zero, norm_zero] at hw; linarith
      · rw [h, sub_zero, norm_one] at hw; linarith
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, zero_sub, norm_neg, norm_one] at hw; linarith
      · rw [h, sub_self, norm_zero] at hw; linarith
  · rw [coneFinite_norm c₀ w hsq]
    have hpos : 0 < 1 / 2 - ‖planeCoords (w - c₀)‖ := by linarith
    rw [div_lt_iff₀ hpos]
    have h4 : ‖planeCoords (w - c₀)‖ * (4 * (1 + ρ)) ≤ ρ := by
      rwa [le_div_iff₀ (by positivity)] at hs
    nlinarith [norm_nonneg (planeCoords (w - c₀))]

private theorem cusp_circle_mem (ρ : ℝ) (hρ : 0 < ρ) (w : ℂ) (hw : ‖w‖ = 4 + 2 / ρ) :
    (w ≠ 0 ∧ w ≠ 1) ∧ w ∈ cuspExterior ∧ ‖cuspFinite w‖ < ρ := by
  have ha : 0 < 1 / ρ := by positivity
  have h2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hbig : 1 + 1 / ρ < ‖planeCoords (w - 1 / 2)‖ := by
    rw [lt_norm_planeCoords_iff _ (by positivity)]
    by_contra hcon
    push Not at hcon
    have him := abs_le.mp hcon.1
    have hre := abs_le.mp hcon.2
    rw [hw, h2] at hsq
    nlinarith
  have hext : w ∈ cuspExterior := by
    change 1 < ‖planeCoords (w - 1 / 2)‖
    linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hext, ?_⟩
  · rw [h, norm_zero] at hw; linarith
  · rw [h, norm_one] at hw; linarith
  · rw [cuspFinite_norm w hext]
    have hpos : 1 / ρ < ‖planeCoords (w - 1 / 2)‖ - 1 := by linarith
    calc 1 / (‖planeCoords (w - 1 / 2)‖ - 1) < 1 / (1 / ρ) := one_div_lt_one_div_of_lt ha hpos
      _ = ρ := one_div_one_div ρ

private theorem exp_two_pi_I_one : Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ)) = 1 := by
  simp [Complex.exp_two_pi_mul_I]

private theorem exp_two_pi_I_zero : Complex.exp (2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ)) = 1 := by
  simp

private theorem nonempty_radialCircle (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    Nonempty (RadialCircle i ρ) := by
  have hcone : ∀ (c₀ : ℂ), (c₀ = 0 ∨ c₀ = 1) → ∀ t : unitInterval,
      ‖(c₀ + ((ρ / (4 * (1 + ρ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) - c₀‖ =
        ρ / (4 * (1 + ρ)) := fun c₀ _ t => by
    rw [add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_one]
  fin_cases i
  · let R : ℝ := 4 + 2 / ρ
    have hR : 0 < R := by positivity
    have hn : ∀ t : unitInterval,
        ‖(0 : ℂ) + (R : ℂ) * Complex.exp ((-2 : ℝ) * Real.pi * Complex.I * (t : ℝ))‖ = R := fun t => by
      rw [zero_add, norm_mul, show ((-2 : ℝ) : ℂ) * Real.pi * Complex.I * (t : ℝ) =
        -2 * Real.pi * Complex.I * (t : ℝ) by push_cast; ring, norm_exp_neg_two_pi_I_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le, mul_one]
    let f : unitInterval → ℂ := fun t => 0 + (R : ℂ) * Complex.exp ((-2 : ℝ) * Real.pi * Complex.I * (t : ℝ))
    have hmem := fun t => cusp_circle_mem ρ hρ (f t) (hn t)
    refine ⟨⟨_, twicePuncturedLoop f (continuous_circle 0 R (-2)) (fun t => (hmem t).1) (by
      simp only [f]
      congr 1
      rw [show ((-2 : ℝ) : ℂ) * Real.pi * Complex.I * ((1 : unitInterval) : ℝ) =
        -(2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I]
      simp), R⁻¹, inv_pos.2 hR, fun t => ?_, fun t => ⟨(hmem t).2.1, (hmem t).2.2⟩⟩⟩
    change (f t)⁻¹ = _
    simp only [f, zero_add]
    rw [mul_inv, ← Complex.exp_neg, Complex.ofReal_inv]
    push_cast
    ring_nf
  · let f : unitInterval → ℂ := fun t =>
      0 + ((ρ / (4 * (1 + ρ)) : ℝ) : ℂ) * Complex.exp ((2 : ℝ) * Real.pi * Complex.I * (t : ℝ))
    have hmem := fun t => cone_circle_mem 0 (Or.inl rfl) ρ hρ (f t) (by
      simpa only [f, Complex.ofReal_ofNat] using hcone 0 (Or.inl rfl) t)
    refine ⟨⟨_, twicePuncturedLoop f (continuous_circle 0 _ 2) (fun t => (hmem t).1) (by
      simp only [f, Complex.ofReal_ofNat]
      rw [exp_two_pi_I_one, exp_two_pi_I_zero]), ρ / (4 * (1 + ρ)), by positivity,
      fun t => ?_, fun t => ⟨(hmem t).2.1, (hmem t).2.2⟩⟩⟩
    change f t = _
    simp only [f, zero_add, Complex.ofReal_ofNat]
  · let f : unitInterval → ℂ := fun t =>
      1 + ((ρ / (4 * (1 + ρ)) : ℝ) : ℂ) * Complex.exp ((2 : ℝ) * Real.pi * Complex.I * (t : ℝ))
    have hmem := fun t => cone_circle_mem 1 (Or.inr rfl) ρ hρ (f t) (by
      simpa only [f, Complex.ofReal_ofNat] using hcone 1 (Or.inr rfl) t)
    refine ⟨⟨_, twicePuncturedLoop f (continuous_circle 1 _ 2) (fun t => (hmem t).1) (by
      simp only [f, Complex.ofReal_ofNat]
      rw [exp_two_pi_I_one, exp_two_pi_I_zero]), ρ / (4 * (1 + ρ)), by positivity,
      fun t => ?_, fun t => ⟨(hmem t).2.1, (hmem t).2.2⟩⟩⟩
    change f t - 1 = _
    simp only [f, add_sub_cancel_left, Complex.ofReal_ofNat]


private theorem nativeRadialPunctured_le (i : Fin 3) (ρ : ℝ) :
    (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)) ≤ nativePunctureOpen i :=
  fun _ hu => nativeRadialDisc_le i ρ hu

/-- The chosen circle in `D_ρ ∩ B°`. -/
private def radialCircle (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) : RadialCircle i ρ :=
  Classical.choice (nonempty_radialCircle i ρ hρ)

private theorem radialCircle_mem (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) (t : unitInterval) :
    nativeFiniteCoordinate.symm ((radialCircle i ρ hρ).loop t) ∈ (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)) := by
  change (nativeFiniteCoordinate.symm _).val ∈ nativeRadialDisc i ρ
  rw [mem_nativeRadialDisc_regular, Homeomorph.apply_symm_apply]
  exact (radialCircle i ρ hρ).loop_mem t

private def radialPoint (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)) :=
  ⟨nativeFiniteCoordinate.symm (radialCircle i ρ hρ).point, by
    have := radialCircle_mem i ρ hρ 0
    rwa [(radialCircle i ρ hρ).loop.source] at this⟩

private def radialLoop (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    Path (radialPoint i ρ hρ) (radialPoint i ρ hρ) where
  toFun t := ⟨nativeFiniteCoordinate.symm ((radialCircle i ρ hρ).loop t), radialCircle_mem i ρ hρ t⟩
  continuous_toFun :=
    (nativeFiniteCoordinate.symm.continuous.comp (radialCircle i ρ hρ).loop.continuous).subtype_mk _
  source' := Subtype.ext (by simp [radialPoint])
  target' := Subtype.ext (by simp [radialPoint])

/-- The inclusion `D_ρ ∩ B° → Aᵢ`. -/
private def radialInclusion (i : Fin 3) (ρ : ℝ) :
    C((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)), nativePuncturedDisc i) :=
  ⟨fun u => ⟨u.1, nativeRadialPunctured_le i ρ u.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The radial circle winds once about the puncture. -/
private theorem windingHom_radialLoop (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) :
    RiemannSurface.PuncturedDisc.windingHom (peripheralWinding i)
      (radialInclusion i ρ (radialPoint i ρ hρ)) (Real.log (radialCircle i ρ hρ).radius) (by
        change Complex.exp _ = peripheralShift i
          (nativeFiniteCoordinate (nativeFiniteCoordinate.symm (radialCircle i ρ hρ).point)).1
        rw [Homeomorph.apply_symm_apply, ← (radialCircle i ρ hρ).loop.source,
          (radialCircle i ρ hρ).loop_eq 0, ← Complex.ofReal_exp,
          Real.exp_log (radialCircle i ρ hρ).radius_pos]
        simp)
      (Path.Homotopic.Quotient.mk ((radialLoop i ρ hρ).map (radialInclusion i ρ).continuous)) =
      Multiplicative.ofAdd 1 := by
  refine RiemannSurface.PuncturedDisc.windingHom_mk _ _ _ _ _
    (RiemannSurface.PuncturedDisc.cPath
      (fun t => ((Real.log (radialCircle i ρ hρ).radius : ℝ) : ℂ) +
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) (by fun_prop) (by simp) (by simp))
    fun t => ?_
  change Complex.exp (((Real.log (radialCircle i ρ hρ).radius : ℝ) : ℂ) +
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
    peripheralShift i (nativeFiniteCoordinate
      (nativeFiniteCoordinate.symm ((radialCircle i ρ hρ).loop t))).1
  rw [Homeomorph.apply_symm_apply, (radialCircle i ρ hρ).loop_eq t,
    RiemannSurface.PuncturedDisc.exp_log_real (radialCircle i ρ hρ).radius_pos]
  push_cast
  ring_nf

/-- The radial circle moved to `y ∈ D_ρ ∩ B°` along a path in `D_ρ ∩ B°`. -/
private def radialLoopAt (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) :
    Path y y :=
  haveI := nativeRadialPunctured_pathConnected i ρ hρ
  ((PathConnectedSpace.somePath y (radialPoint i ρ hρ)).trans (radialLoop i ρ hρ)).trans
    (PathConnectedSpace.somePath y (radialPoint i ρ hρ)).symm

/-- Conjugated back to `yᵢ` along a path `τ` in `Aᵢ`, the moved radial circle is the peripheral
circle: both wind once. -/
private theorem radialLoopAt_conj (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ) (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (peripheralPoint i) (radialInclusion i ρ y)) :
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((τ.trans ((radialLoopAt i ρ hρ y).map (radialInclusion i ρ).continuous)).trans τ.symm)) :
        FundamentalGroup (nativePuncturedDisc i) (peripheralPoint i)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (peripheralLoop i)) := by
  apply (bijective_of_zpowers_eq_top _
    (exists_zpowers_eq_top_of_homeomorph (nativePuncturedDiscHomeo i) _) _
    (peripheralWindingHom_loop i)).1
  rw [peripheralWindingHom_loop]
  have := nativeRadialPunctured_pathConnected i ρ hρ
  have hne : ∀ u : nativePuncturedDisc i, ((peripheralWinding i u : {z : ℂ // z ≠ 0}) : ℂ) ≠ 0 :=
    fun u => (peripheralWinding i u).2
  have h1 := RiemannSurface.PuncturedDisc.windingHom_conj (peripheralWinding i)
    (Real.log (peripheralWitness i).radius)
    (Complex.log (peripheralWinding i (radialInclusion i ρ y)))
    (by
      change Complex.exp _ = peripheralShift i
        (nativeFiniteCoordinate (nativeFiniteCoordinate.symm (peripheralWitness i).point)).1
      rw [Homeomorph.apply_symm_apply, ← (peripheralWitness i).loop.source,
        (peripheralWitness i).loop_eq 0, ← Complex.ofReal_exp,
        Real.exp_log (peripheralWitness i).radius_pos]
      simp)
    (Complex.exp_log (hne _)) τ ((radialLoopAt i ρ hρ y).map (radialInclusion i ρ).continuous)
  refine (h1.trans ?_)
  unfold radialLoopAt
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  have h2 := RiemannSurface.PuncturedDisc.windingHom_conj (peripheralWinding i)
    (Complex.log (peripheralWinding i (radialInclusion i ρ y)))
    (Real.log (radialCircle i ρ hρ).radius) (Complex.exp_log (hne _)) (by
        change Complex.exp _ = peripheralShift i
          (nativeFiniteCoordinate (nativeFiniteCoordinate.symm (radialCircle i ρ hρ).point)).1
        rw [Homeomorph.apply_symm_apply, ← (radialCircle i ρ hρ).loop.source,
          (radialCircle i ρ hρ).loop_eq 0, ← Complex.ofReal_exp,
          Real.exp_log (radialCircle i ρ hρ).radius_pos]
        simp)
    ((PathConnectedSpace.somePath y (radialPoint i ρ hρ)).map (radialInclusion i ρ).continuous)
    ((radialLoop i ρ hρ).map (radialInclusion i ρ).continuous)
  exact h2.trans (windingHom_radialLoop i ρ hρ)


/-- The lift from `e₀` of the marked path `λᵢ` followed by a path `τ` in `Aᵢ`. -/
def nativePunctureTransportLift (i : Fin 3)
    (y : nativePunctureOpen i)
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i) y) :
    {v : NativeParabolicCover // nativeParabolicProjection v = y.val} :=
  ⟨(nativeParabolicCovering.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk ((nativeThreePunctureMarking.val.paths i).trans
        (τ.map continuous_subtype_val))) ⟨nativeParabolicBasepoint, rfl⟩).1,
    (nativeParabolicCovering.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk ((nativeThreePunctureMarking.val.paths i).trans
        (τ.map continuous_subtype_val))) ⟨nativeParabolicBasepoint, rfl⟩).2⟩

/-- The local deck monodromy at the lift `v` of a path `σ` is the deck monodromy at `e₀` of the
conjugated loop. -/
private theorem localDeckMonodromyHom_apply_of_conj {E X G : Type} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    {U : Opens X} {x : X} (e₀ : p ⁻¹' {x}) (v : E) (hvU : p v ∈ U) (σ : Path x (p v))
    (γ : Path (⟨p v, hvU⟩ : U) ⟨p v, hvU⟩)
    (hv : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk σ) e₀ = ⟨v, rfl⟩) :
    PrincipalCoverLocalSystem.localDeckMonodromyHom hp (⟨v, hvU⟩ : PrincipalCoverLocalSystem.LiftedOpen p U)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      PrincipalCoverLocalSystem.deckMonodromyHom hp e₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (σ.trans ((γ.map continuous_subtype_val).trans σ.symm)))) := by
  have hassoc : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (σ.trans ((γ.map continuous_subtype_val).trans σ.symm))) : FundamentalGroup X x) =
      ((Path.Homotopic.Quotient.mk σ).trans
        (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))).trans
          (Path.Homotopic.Quotient.mk σ).symm := by
    rw [Path.Homotopic.Quotient.trans_assoc]
    rfl
  rw [hassoc]
  change ((hp.fundamentalGroupToMulOpposite ⟨v, rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)))).unop)⁻¹ =
    ((hp.fundamentalGroupToMulOpposite e₀
      (((Path.Homotopic.Quotient.mk σ).trans
        (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))).trans
          (Path.Homotopic.Quotient.mk σ).symm)).unop)⁻¹
  rw [RiemannSurface.PuncturedDisc.deck_conj, hv]

/-- Regrouping a loop conjugated by a composite path. -/
private theorem conj_trans_class {X : Type} [TopologicalSpace X] {x a b : X} (lam : Path x a)
    (μ : Path a b) (ν : Path b b) :
    (Path.Homotopic.Quotient.mk ((lam.trans μ).trans (ν.trans (lam.trans μ).symm)) :
      Path.Homotopic.Quotient x x) =
      Path.Homotopic.Quotient.mk (lam.trans (((μ.trans ν).trans μ.symm).trans lam.symm)) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    RiemannSurface.PuncturedDisc.quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]

/-- Mapping a conjugation identity of loops in an open subspace into the ambient space. -/
private theorem map_conj_class {X : Type} [TopologicalSpace X] {A : Opens X} {a b : A}
    (τ : Path a b) (ℓ : Path b b) (γ : Path a a)
    (h : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm)) :
      FundamentalGroup A a) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
    (Path.Homotopic.Quotient.mk (((τ.map continuous_subtype_val).trans
      (ℓ.map continuous_subtype_val)).trans (τ.map continuous_subtype_val).symm) :
        Path.Homotopic.Quotient a.1 a.1) =
      Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val) := by
  have := congrArg (fun q : Path.Homotopic.Quotient a a =>
    q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) h
  simp only [← Path.Homotopic.Quotient.mk_map] at this
  rwa [Path.map_trans, Path.map_trans, ← Path.map_symm] at this

/-- A loop `ν` conjugated by `λ μ` is `γ` conjugated by `λ` when `μ ν μ⁻¹ ≃ γ`. -/
private theorem conj_loop_eq {X : Type} [TopologicalSpace X] {x a b : X} (lam : Path x a)
    (μ : Path a b) (ν : Path b b) (γ : Path a a)
    (h : (Path.Homotopic.Quotient.mk ((μ.trans ν).trans μ.symm) : Path.Homotopic.Quotient a a) =
      Path.Homotopic.Quotient.mk γ) :
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((lam.trans μ).trans (ν.trans (lam.trans μ).symm))) : FundamentalGroup X x) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lam.trans (γ.trans lam.symm))) := by
  change (Path.Homotopic.Quotient.mk ((lam.trans μ).trans (ν.trans (lam.trans μ).symm)) :
    Path.Homotopic.Quotient x x) = _
  rw [conj_trans_class, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]

/-- The lift `v'` over `y ∈ D_ρ ∩ B°` of `λᵢ τ`, as a point over `D_ρ ∩ B°`. -/
private def radialBase (i : Fin 3) (ρ : ℝ) (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    PrincipalCoverLocalSystem.LiftedOpen nativeParabolicProjection ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) :=
  ⟨(nativePunctureTransportLift i _ τ).val, by
    rw [(nativePunctureTransportLift i _ τ).property]
    exact y.property⟩

/-- The local deck monodromy of `D_ρ ∩ B°` at `v'` takes the moved radial circle to `wᵢ⁻¹`. -/
private theorem radial_localDeckMonodromy (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    (AddEquiv.Parabolic.punctureLoop i)⁻¹ ∈
      (PrincipalCoverLocalSystem.localDeckMonodromyHom nativeParabolicCovering
        (radialBase i ρ y τ)).range := by
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((radialLoopAt i ρ hρ y).cast (Subtype.ext (nativePunctureTransportLift i _ τ).property)
      (Subtype.ext (nativePunctureTransportLift i _ τ).property))), ?_⟩
  have h := localDeckMonodromyHom_apply_of_conj nativeParabolicCovering
    (⟨nativeParabolicBasepoint, rfl⟩ : nativeParabolicProjection ⁻¹'
      {nativeParabolicProjection nativeParabolicBasepoint})
    (nativePunctureTransportLift i _ τ).1 (radialBase i ρ y τ).2
    (((nativeThreePunctureMarking.val.paths i).trans (τ.map continuous_subtype_val)).cast rfl
      (nativePunctureTransportLift i _ τ).2)
    ((radialLoopAt i ρ hρ y).cast (Subtype.ext (nativePunctureTransportLift i _ τ).property)
      (Subtype.ext (nativePunctureTransportLift i _ τ).property))
    (Subtype.ext rfl)
  refine h.trans ?_
  have hU := map_conj_class (A := nativePuncturedDisc i)
    (τ : Path (peripheralPoint i) (radialInclusion i ρ y))
    ((radialLoopAt i ρ hρ y).map (radialInclusion i ρ).continuous) (peripheralLoop i)
    (radialLoopAt_conj i ρ hρ y τ)
  have hX := conj_loop_eq (peripheralPath i) _ _ _ hU
  change TopCat.Sheaf.Parabolic.coverLoopMonodromy regularOpen nativeParabolicProjection
    nativeParabolicCovering nativeParabolicBasepoint _ = _
  rw [nativeParabolicMonodromy_eq]
  exact (congrArg nativeFundamentalMarking hX).trans (nativeFundamentalMarking_peripheralLoop i)


private theorem nativePunctureComponentData_component (i : Fin 3) :
    (nativePunctureComponentData i).component = connectedComponent (nativePunctureBase i) :=
  rfl

/-- The lift `v'` lies in the component of `vᵢ` over `Aᵢ`: the lift of `τ` from `vᵢ` joins them. -/
private theorem radialBase_mem_component (i : Fin 3) (ρ : ℝ) (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    PrincipalCoverLocalSystem.liftedInclusion nativeParabolicProjection
      (nativeRadialPunctured_le i ρ) (radialBase i ρ y τ) ∈
        connectedComponent (nativePunctureBase i) := by
  let τU := τ.map continuous_subtype_val
  have hstart : τU 0 = nativeParabolicProjection (nativePunctureLift i).1 := by
    rw [τU.source]
    exact (nativePunctureLift i).2.symm
  let Γ := nativeParabolicCovering.isCoveringMap.liftPath τU (nativePunctureLift i).1 hstart
  have hΓ := nativeParabolicCovering.isCoveringMap.liftPath_lifts τU (nativePunctureLift i).1 hstart
  let Γ' : unitInterval → PrincipalCoverLocalSystem.LiftedOpen nativeParabolicProjection
      (nativePunctureOpen i) := fun t => ⟨Γ t, by
    have h := congrFun hΓ t
    simp only [Function.comp_apply] at h
    rw [h]
    exact (τ.toContinuousMap t).2⟩
  have hc : Continuous Γ' := Γ.continuous.subtype_mk _
  have h0 : Γ' 0 = nativePunctureBase i :=
    Subtype.ext (nativeParabolicCovering.isCoveringMap.liftPath_zero τU _ hstart)
  have h1 : Γ' 1 = PrincipalCoverLocalSystem.liftedInclusion nativeParabolicProjection
      (nativeRadialPunctured_le i ρ) (radialBase i ρ y τ) := by
    apply Subtype.ext
    change Γ 1 = (nativeParabolicCovering.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk ((nativeThreePunctureMarking.val.paths i).trans τU))
      ⟨nativeParabolicBasepoint, rfl⟩).1
    rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
    rfl
  rw [← h0, ← h1]
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩

/-- Over `D_ρ ∩ B°` the component of `v'` has stabilizer generated by `wᵢ`. -/
private theorem radial_stabilizer (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i))
    (g : FreeGroup (Fin 2)) :
    PrincipalCoverLocalSystem.liftedAction nativeParabolicProjection nativeParabolicCovering
      ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) g (radialBase i ρ y τ) ∈ connectedComponent (radialBase i ρ y τ) ↔
      ∃ k : ℤ, g = AddEquiv.Parabolic.punctureLoop i ^ k := by
  have := locallyPathConnected_liftedOpen ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
  constructor
  · intro hg
    let ι := PrincipalCoverLocalSystem.liftedInclusion nativeParabolicProjection
      (nativeRadialPunctured_le i ρ)
    have hsub : ι '' connectedComponent (radialBase i ρ y τ) ⊆
        connectedComponent (ι (radialBase i ρ y τ)) :=
      (isPreconnected_connectedComponent.image ι ι.continuous.continuousOn).subset_connectedComponent
        ⟨_, mem_connectedComponent, rfl⟩
    have hb := radialBase_mem_component i ρ y τ
    have heq : connectedComponent (ι (radialBase i ρ y τ)) =
        connectedComponent (nativePunctureBase i) := (connectedComponent_eq hb).symm
    have hc : ι (radialBase i ρ y τ) ∈ (nativePunctureComponentData i).component := by
      rw [nativePunctureComponentData_component]; exact hb
    have hd : ι (PrincipalCoverLocalSystem.liftedAction nativeParabolicProjection
        nativeParabolicCovering ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) g (radialBase i ρ y τ)) ∈
          (nativePunctureComponentData i).component := by
      rw [nativePunctureComponentData_component, ← heq]
      exact hsub ⟨_, hg, rfl⟩
    exact (nativePunctureComponentData i).overlap_cyclic g _ _ hc hd (Subtype.ext rfl)
  · rintro ⟨k, rfl⟩
    rw [PrincipalCoverLocalSystem.liftedAction_mem_connectedComponent_iff_inv_mem_localDeckMonodromy_range,
      ← inv_zpow]
    exact Subgroup.zpow_mem _ (radial_localDeckMonodromy i ρ hρ y τ) k

/-- Over `D_ρ ∩ B°`, the component of `v'` with stabilizer `⟨wᵢ⟩`. -/
private def radialComponentData (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    PrincipalCoverLocalSystem.CyclicComponentData nativeParabolicProjection nativeParabolicCovering
      ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) (AddEquiv.Parabolic.punctureLoop i) :=
  haveI := locallyPathConnected_liftedOpen ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
  PrincipalCoverLocalSystem.CyclicComponentData.ofPathConnectedComponentStabilizer
    (nativeRadialPunctured_pathConnected i ρ hρ) (radialBase i ρ y τ) (radial_stabilizer i ρ hρ y τ)

private theorem radialComponentData_base (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    (radialComponentData i ρ hρ y τ).base = radialBase i ρ y τ :=
  rfl

/-- Evaluation at `v'` of the sections over `D_ρ ∩ B°`. -/
private def radialEvaluation (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    (RegularSheaf 0 n).obj.obj (op ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))) ≃+ nativePunctureFixed n i :=
  (nativeParabolicSheafIsoApp n ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))).trans
    ((radialComponentData i ρ hρ y τ).sectionsEquiv (nativePunctureFixed n i)
      (mem_nativePunctureFixed n i))

private theorem radialEvaluation_apply (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i))
    (s : (RegularSheaf 0 n).obj.obj
      (op (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))) :
    (radialEvaluation n i ρ hρ y τ s).val =
      ((nativeParabolicSheafIso n).hom.hom.app
        (op (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) s).val
        ⟨(nativePunctureTransportLift i _ τ).val,
          by rw [(nativePunctureTransportLift i _ τ).property]; exact y.property⟩ := by
  change ((nativeParabolicSheafIsoApp n _ s).1 (radialComponentData i ρ hρ y τ).base) = _
  rw [nativeParabolicSheafIsoApp_apply, radialComponentData_base]
  rfl

/-- Restriction from `Aᵢ` to `D_ρ ∩ B°` is compatible with the two evaluations. -/
private theorem radialEvaluation_restrict (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i))
    (s : (RegularSheaf 0 n).obj.obj (op (nativePunctureOpen i))) :
    radialEvaluation n i ρ hρ y τ
      ((RegularSheaf 0 n).presheaf.map (homOfLE (nativeRadialPunctured_le i ρ)).op s) =
      (nativeParabolicPunctureEvaluation n i).val s := by
  have hnat : nativeParabolicSheafIsoApp n ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
      ((RegularSheaf 0 n).presheaf.map (homOfLE (nativeRadialPunctured_le i ρ)).op s) =
      PrincipalCoverLocalSystem.restrict nativeParabolicProjection nativeParabolicCovering
        (nativeRadialPunctured_le i ρ) (nativeParabolicSheafIsoApp n (nativePunctureOpen i) s) := by
    rw [nativeParabolicSheafIsoApp_apply, nativeParabolicSheafIsoApp_apply]
    have h := ConcreteCategory.congr_hom
      (nativeParabolicSheafIso_restrict n (nativePunctureOpen i) ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
        (nativeRadialPunctured_le i ρ)) s
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  change (radialComponentData i ρ hρ y τ).sectionEvaluation (nativePunctureFixed n i)
      (mem_nativePunctureFixed n i) (nativeParabolicSheafIsoApp n ((TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
        ((RegularSheaf 0 n).presheaf.map (homOfLE (nativeRadialPunctured_le i ρ)).op s)) =
    (nativePunctureComponentData i).sectionEvaluation (nativePunctureFixed n i)
      (mem_nativePunctureFixed n i) (nativeParabolicSheafIsoApp n (nativePunctureOpen i) s)
  rw [hnat]
  refine PrincipalCoverLocalSystem.CyclicComponentData.sectionEvaluation_restrict _ _ _ _ _ ?_ _
  rw [radialComponentData_base, nativePunctureComponentData_component]
  exact radialBase_mem_component i ρ y τ


/-- The map `ker(A(aᵢ) - 1) → (j_* j^* F)_{pᵢ}`: the germ at `pᵢ` of the section over `Aᵢ`. -/
private def nativePunctureGerm (n : ℕ) (i : Fin 3) :
    nativePunctureFixed n i →+
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (DirectImage 0 n)
        (nativeThreePunctureMarking.val.points i) :=
  (ConcreteCategory.hom
    (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).presheaf.germ
      (nativeThreePunctureMarking.val.disc i) (nativeThreePunctureMarking.val.points i)
      (nativeThreePunctureMarking.val.point_mem i))).comp
    (nativeParabolicPunctureEvaluation n i).val.symm.toAddMonoidHom

/-- The germ of the section over `Aᵢ` with the value of a section `s` over `D_ρ ∩ B°` at `v'` is the
germ of `s`. -/
private theorem nativePunctureGerm_radial (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (y : (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ)))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i))
    (s : ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).obj.obj
      (op (nativeRadialDisc i ρ))) :
    nativePunctureGerm n i (radialEvaluation n i ρ hρ y τ s) =
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).presheaf.germ
        (nativeRadialDisc i ρ) (nativeThreePunctureMarking.val.points i)
        (nativeRadialDisc_point_mem i ρ hρ) s := by
  have hr : (RegularSheaf 0 n).presheaf.map (homOfLE (nativeRadialPunctured_le i ρ)).op
      ((nativeParabolicPunctureEvaluation n i).val.symm (radialEvaluation n i ρ hρ y τ s)) = s :=
    (radialEvaluation n i ρ hρ y τ).injective (by
      rw [radialEvaluation_restrict, AddEquiv.apply_symm_apply])
  refine (TopCat.Presheaf.germ_res_apply
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).presheaf
    (homOfLE (nativeRadialDisc_le i ρ)) _ (nativeRadialDisc_point_mem i ρ hρ) _).symm.trans ?_
  exact congrArg _ hr

/-- A section with zero germ at `x` restricts to zero on a neighbourhood of `x` inside `D`. -/
private theorem germ_eq_zero_res {X : TopCat.{0}} (G : TopCat.Sheaf AddCommGrpCat.{0} X)
    {D : Opens X} {x : X} (hx : x ∈ D) (t : G.obj.obj (op D))
    (h : G.presheaf.germ D x hx t = 0) :
    ∃ V : Opens X, x ∈ V ∧ ∃ hVD : V ≤ D, G.presheaf.map (homOfLE hVD).op t = 0 := by
  obtain ⟨V, hV, iU, iV, he⟩ := TopCat.Presheaf.germ_eq G.presheaf x hx hx t 0
    (h.trans (map_zero _).symm)
  refine ⟨V, hV, iU.le, ?_⟩
  have hi : homOfLE iU.le = iU := Subsingleton.elim _ _
  rw [hi, he, map_zero]

private theorem res_eq_zero_of_le {X : TopCat.{0}} (G : TopCat.Sheaf AddCommGrpCat.{0} X)
    {D V W : Opens X} (hVD : V ≤ D) (hWV : W ≤ V) (t : G.obj.obj (op D))
    (h : G.presheaf.map (homOfLE hVD).op t = 0) :
    G.presheaf.map (homOfLE (hWV.trans hVD)).op t = 0 := by
  rw [show (homOfLE (hWV.trans hVD)).op = (homOfLE hVD).op ≫ (homOfLE hWV).op from
    Subsingleton.elim _ _, Functor.map_comp, ConcreteCategory.comp_apply, h, map_zero]

private theorem nativePunctureGerm_injective (n : ℕ) (i : Fin 3) :
    Function.Injective (nativePunctureGerm n i) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨V, hV, hVD, hres⟩ := germ_eq_zero_res
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n))
    (nativeThreePunctureMarking.val.point_mem i) _ hm
  obtain ⟨ρ, hρ, hρV⟩ := nativeRadialDisc_cofinal i V hV
  have hres' := res_eq_zero_of_le _ hVD hρV _ hres
  let y := radialPoint i ρ hρ
  have : PathConnectedSpace (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen
      (nativeThreePunctureMarking.val.disc i)) := nativePunctureOpen_pathConnected i
  let τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i) :=
    PathConnectedSpace.somePath _ _
  have h1 := radialEvaluation_restrict n i ρ hρ y τ ((nativeParabolicPunctureEvaluation n i).val.symm m)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [← h1]
  exact (congrArg (radialEvaluation n i ρ hρ y τ) hres').trans (map_zero _)

private theorem nativePunctureGerm_surjective (n : ℕ) (i : Fin 3) :
    Function.Surjective (nativePunctureGerm n i) := by
  intro t
  let G := (TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)
  obtain ⟨V, -, hV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq G.presheaf t
    (nativeThreePunctureMarking.val.point_mem i)
  obtain ⟨ρ, hρ, hρV⟩ := nativeRadialDisc_cofinal i V hV
  let y := radialPoint i ρ hρ
  have : PathConnectedSpace (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen
      (nativeThreePunctureMarking.val.disc i)) := nativePunctureOpen_pathConnected i
  let τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i) :=
    PathConnectedSpace.somePath _ _
  refine ⟨radialEvaluation n i ρ hρ y τ (G.presheaf.map (homOfLE hρV).op s), ?_⟩
  rw [nativePunctureGerm_radial]
  exact TopCat.Presheaf.germ_res_apply G.presheaf (homOfLE hρV) _ _ s

/-- The stalk `(j_* j^* F)_{pᵢ}` of the nearby sections at the `i`-th puncture is the subgroup
fixed by `A(aᵢ)`. -/
def nativeParabolicPunctureStalkEvaluation (n : ℕ) (i : Fin 3) :
    TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (DirectImage 0 n)
      (nativeThreePunctureMarking.val.points i) ≃+ nativePunctureFixed n i :=
  (AddEquiv.ofBijective (nativePunctureGerm n i)
    ⟨nativePunctureGerm_injective n i, nativePunctureGerm_surjective n i⟩).symm

/-- On the germ of a section over a radial disc, the stalk evaluation is the value of `ε` of the
section at the lift of `λᵢ τ`, equation (18n2) before the unit. -/
theorem nativeParabolicPunctureStalkEvaluation_germ
    (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (s : ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).obj.obj
      (op (nativeRadialDisc i ρ)))
    (y : TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    (nativeParabolicPunctureStalkEvaluation n i
      (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (DirectImage 0 n)).presheaf.germ
        (nativeRadialDisc i ρ) (nativeThreePunctureMarking.val.points i)
        (nativeRadialDisc_point_mem i ρ hρ) s)).val =
    ((nativeParabolicSheafIso n).hom.hom.app
      (op (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))) s).val
      ⟨(nativePunctureTransportLift i _ τ).val,
        by rw [(nativePunctureTransportLift i _ τ).property]; exact y.property⟩ := by
  rw [← nativePunctureGerm_radial n i ρ hρ y τ s]
  have h := (AddEquiv.ofBijective (nativePunctureGerm n i)
    ⟨nativePunctureGerm_injective n i, nativePunctureGerm_surjective n i⟩).symm_apply_apply
      (radialEvaluation n i ρ hρ y τ s)
  exact (congrArg Subtype.val h).trans (radialEvaluation_apply n i ρ hρ y τ s)


/-- The unit square at the `i`-th puncture: the stalk evaluation of the unit `F → j_* j^* F` on the
germ of a section `s` over a radial disc is the regular stalk comparison at the lift `v'` of `λᵢ τ`,
applied to the germ at `p(v')` of the restricted representative, equation (18n2). -/
theorem nativeParabolicPunctureUnit_square
    (n : ℕ) (i : Fin 3) (ρ : ℝ) (hρ : 0 < ρ)
    (s : (DirectImage 0 n).obj.obj (op (nativeRadialDisc i ρ)))
    (y : TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))
    (τ : Path (nativeThreePunctureMarking.val.annulusPoint i)
      (⟨y.val, nativeRadialDisc_le i ρ y.property⟩ : nativePunctureOpen i)) :
    (nativeParabolicPunctureStalkEvaluation n i
      (TopCat.Sheaf.OpenRestriction.nearbyStalkUnit regularOpen (DirectImage 0 n)
        (nativeThreePunctureMarking.val.points i)
        ((DirectImage 0 n).presheaf.germ (nativeRadialDisc i ρ)
          (nativeThreePunctureMarking.val.points i) (nativeRadialDisc_point_mem i ρ hρ) s))).val =
    (nativeParabolicComparisonData n).stalkMap (nativePunctureTransportLift i _ τ).val
      ((RegularSheaf 0 n).presheaf.germ
        (TopCat.Sheaf.Parabolic.puncturedDiscOpen regularOpen (nativeRadialDisc i ρ))
        (nativeParabolicProjection (nativePunctureTransportLift i _ τ).val)
        (by rw [(nativePunctureTransportLift i _ τ).property]; exact y.property)
        (((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app (DirectImage 0 n)).hom.app
          (op (nativeRadialDisc i ρ)) s)) := by
  have hu := ConcreteCategory.congr_hom
    (TopCat.Sheaf.OpenRestriction.germ_nearbyStalkUnit regularOpen (DirectImage 0 n)
      (nativeThreePunctureMarking.val.points i) (nativeRadialDisc i ρ)
      (nativeRadialDisc_point_mem i ρ hρ)) s
  simp only [ConcreteCategory.comp_apply] at hu
  rw [hu, nativeParabolicPunctureStalkEvaluation_germ n i ρ hρ _ y τ]
  rfl

/-! ### Peripheral periods of crossed cocycles (textbook P018o) -/

/-- The marked annular period of a cochain `c : F₂ → Hⁿ⁺¹(T⁴; ℤ)` at the `i`-th puncture: the class
of `c(wᵢ)` modulo `(A(aᵢ) - 1) Hⁿ⁺¹(T⁴; ℤ)`. -/
def nativeParabolicPeriod (n : ℕ) (i : Fin 3)
    (c : FreeGroup (Fin 2) → TorusCohomology (n + 1)) :
    TorusCohomology (n + 1) ⧸
      (AddEquiv.Parabolic.difference
        ((DistribMulAction.toAddAut Γ (TorusCohomology (n + 1)))
          ((![a₀, a₁, a₂] : Fin 3 → Γ) i)).toAdd).range :=
  QuotientAddGroup.mk (c (AddEquiv.Parabolic.punctureLoop i))

set_option linter.unusedVariables false in
/-- The period of a crossed cocycle at the `i`-th puncture is the class of its value at the
peripheral loop `wᵢ`, equation (18o). -/
theorem nativeParabolicPeriod_eq (b : Fin 2) (i : Fin 3)
    (c : FreeGroup (Fin 2) → TorusCohomology (b.val + 1))
    (hc : ∀ g h, c (g * h) = c g + g • c h) :
    nativeParabolicPeriod b.val i c = QuotientAddGroup.mk (c (AddEquiv.Parabolic.punctureLoop i)) :=
  rfl

/-! ### The finite points at framing zero (textbook P019, P019a) -/

/-- A morphism of presheaves of abelian groups that is bijective on a cofinal family of
neighbourhoods of `x` induces a bijection of stalks at `x`. -/
private theorem stalkFunctor_map_bijective_of_cofinal {X : TopCat.{0}}
    {F G : TopCat.Presheaf AddCommGrpCat.{0} X} (ψ : F ⟶ G) (x : X)
    (h : ∀ V : Opens X, x ∈ V → ∃ W : Opens X, ∃ _ : W ≤ V, ∃ _ : x ∈ W,
      Function.Bijective (ψ.app (op W))) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map ψ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hxU, s, rfl⟩ := F.exists_germ_eq a
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at ha
    obtain ⟨V, hxV, iU, iV, he⟩ := TopCat.Presheaf.germ_eq G x hxU hxU (ψ.app (op U) s) 0
      (ha.trans (map_zero _).symm)
    obtain ⟨W, hWV, hxW, hbij⟩ := h V hxV
    have hW : ψ.app (op W) (F.map (homOfLE (hWV.trans iU.le)).op s) = 0 := by
      have hnat := ConcreteCategory.congr_hom (ψ.naturality (homOfLE (hWV.trans iU.le)).op) s
      simp only [ConcreteCategory.comp_apply] at hnat
      rw [hnat, show (homOfLE (hWV.trans iU.le)).op = iU.op ≫ (homOfLE hWV).op from
        Subsingleton.elim _ _, Functor.map_comp, ConcreteCategory.comp_apply, he, map_zero, map_zero]
    have hs0 : F.map (homOfLE (hWV.trans iU.le)).op s = 0 :=
      hbij.1 (hW.trans (map_zero _).symm)
    rw [← TopCat.Presheaf.germ_res_apply F (homOfLE (hWV.trans iU.le)) x hxW s, hs0]
    exact map_zero _
  · intro b
    obtain ⟨U, hxU, t, rfl⟩ := G.exists_germ_eq b
    obtain ⟨W, hWU, hxW, hbij⟩ := h U hxU
    obtain ⟨s, hs⟩ := hbij.2 (G.map (homOfLE hWU).op t)
    refine ⟨F.germ W x hxW s, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs, TopCat.Presheaf.germ_res_apply]

/-- `V ∩ B°` lies in `V ∖ {bᵢ}`. -/
private theorem openImage_preimage_le_puncture (i : Fin 2) (V : Opens CompactBaseCat) :
    (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V) ≤
        FinitePoint.Specialization.puncture i V := by
  have e : (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V) = V ⊓ regularOpen :=
    TopologicalSpace.Opens.functor_map_eq_inf regularOpen V
  rw [e]
  rintro y ⟨hyV, hyU⟩
  exact ⟨hyV, fun h => basePoint_notMem_regularOpen i (by rw [← Set.mem_singleton_iff.mp h]; exact hyU)⟩

/-- On a cone disc, `D ∖ {bᵢ}` lies in `D ∩ B°`. -/
private theorem puncture_le_openImage_preimage (i : Fin 2) (d : FinitePoint.Charts.Radius i) :
    FinitePoint.Specialization.puncture i (FinitePoint.Charts.baseDisc i d) ≤
      (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen (FinitePoint.Charts.baseDisc i d)) := by
  have e : (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen (FinitePoint.Charts.baseDisc i d)) =
        FinitePoint.Charts.baseDisc i d ⊓ regularOpen :=
    TopologicalSpace.Opens.functor_map_eq_inf regularOpen _
  rw [e]
  intro y hy
  exact ⟨FinitePoint.Specialization.puncture_le i _ hy,
    FinitePoint.Specialization.puncture_le_regularOpen i d hy⟩

/-- The comparison `Γ(V ∖ {bᵢ}, F) → Γ(V ∩ B°, F) = (j_* j^* F)(V)` by restriction. -/
private def finiteNearbyComparison (i : Fin 2) (r : ℕ) :
    FinitePoint.Specialization.nearbyPresheaf 0 i r ⟶
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
        (ForwardPage.directImage 0 r)).presheaf where
  app V := (ForwardPage.directImage 0 r).obj.map
    (homOfLE (openImage_preimage_le_puncture i V.unop)).op
  naturality V W f := by
    change (ForwardPage.directImage 0 r).obj.map _ ≫ (ForwardPage.directImage 0 r).obj.map _ =
      (ForwardPage.directImage 0 r).obj.map _ ≫ (ForwardPage.directImage 0 r).obj.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (ForwardPage.directImage 0 r).obj.map (Subsingleton.elim _ _)

private theorem finiteNearbyComparison_bijective (i : Fin 2) (r : ℕ)
    (d : FinitePoint.Charts.Radius i) :
    Function.Bijective ((finiteNearbyComparison i r).app (op (FinitePoint.Charts.baseDisc i d))) := by
  have : IsIso (homOfLE (openImage_preimage_le_puncture i (FinitePoint.Charts.baseDisc i d))).op :=
    ⟨(homOfLE (puncture_le_openImage_preimage i d)).op, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstanceAs (IsIso ((ForwardPage.directImage 0 r).obj.map _)))

private theorem finiteNearbyComparison_stalk_bijective (i : Fin 2) (r : ℕ) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
      (FinitePoint.Charts.basePoint i)).map (finiteNearbyComparison i r)) :=
  stalkFunctor_map_bijective_of_cofinal _ _ fun V hV => by
    obtain ⟨d, hd⟩ := FinitePoint.Charts.radius_cofinal i V hV
    exact ⟨_, hd, FinitePoint.Charts.baseDisc_center i d, finiteNearbyComparison_bijective i r d⟩

/-- A map of sections that becomes a restriction after composing with a restriction between equal
opens is itself a restriction. -/
private theorem eq_map_of_comp_map_eq {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X)
    {A B C : Opens X} (u : F.obj (op A) ⟶ F.obj (op B)) (k : op B ⟶ op C) (k' : op C ⟶ op B)
    (c : op A ⟶ op C) (h : u ≫ F.map k = F.map c) (c' : op A ⟶ op B) : u = F.map c' := by
  calc u = u ≫ F.map (k ≫ k') := by
        rw [show k ≫ k' = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
          Category.comp_id]
    _ = F.map (c ≫ k') := by rw [Functor.map_comp, ← Category.assoc, h, Functor.map_comp]
    _ = F.map c' := congrArg F.map (Subsingleton.elim _ _)

/-- The unit `F → j_* j^* F` is the restriction to the punctured neighbourhoods followed by the
comparison. -/
private theorem nearbyUnit_comp_finiteNearbyComparison (i : Fin 2) (r : ℕ) :
    FinitePoint.Specialization.nearbyUnit 0 i r ≫ finiteNearbyComparison i r =
      (ForwardPage.restrictionUnit 0 r).hom := by
  ext V : 2
  have h := TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom
    regularOpen (ForwardPage.directImage 0 r) V.unop
  rw [TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom] at h
  have e : (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V.unop) = V.unop ⊓ regularOpen :=
    TopologicalSpace.Opens.functor_map_eq_inf regularOpen V.unop
  have hu := eq_map_of_comp_map_eq (ForwardPage.directImage 0 r).presheaf _ _
    (eqToHom (congrArg op e).symm) _ h
    ((homOfLE (FinitePoint.Specialization.puncture_le i V.unop)).op ≫
      (homOfLE (openImage_preimage_le_puncture i V.unop)).op)
  refine Eq.trans ?_ hu.symm
  change (ForwardPage.directImage 0 r).obj.map _ ≫ (ForwardPage.directImage 0 r).obj.map _ = _
  rw [← Functor.map_comp]


/-- The finite-point evaluation `(Rʳ f_* ℤ)_{bᵢ} ≃ Hʳ(Sᵢ; ℤ)` at framing zero. -/
def finiteEvaluation_zero (i : Fin 2) (r : ℕ) :
      (TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj (FinitePoint.Charts.basePoint i) : AddCommGrpCat) ≃+
        SingularIntegralCohomology.Coh (TopCat.of (FinitePoint.Space i)) r :=
  FinitePoint.Specialization.epsilon 0 i r

/-- The stalk at `bᵢ` of `j_* j^* Rʳ f_* ℤ` is the stalk of the presheaf `U ↦ Γ(U ∖ {bᵢ}, Rʳ f_* ℤ)`:
on the cone discs the two section groups agree. -/
def finiteNearbyStalkEquiv_zero (i : Fin 2) (r : ℕ) :
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (ForwardPage.directImage 0 r) (FinitePoint.Charts.basePoint i) ≃+
      (TopCat.Presheaf.stalk (FinitePoint.Specialization.nearbyPresheaf 0 i r) (FinitePoint.Charts.basePoint i) : AddCommGrpCat) :=
  (AddEquiv.ofBijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
    (FinitePoint.Charts.basePoint i)).map (finiteNearbyComparison i r)).hom
    (finiteNearbyComparison_stalk_bijective i r)).symm

/-- The comparison carries the stalk unit to the stalk of the restriction to the punctured
neighbourhoods. -/
theorem finiteNearbyStalkEquiv_zero_unit (i : Fin 2) (r : ℕ)
      (x : (TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj (FinitePoint.Charts.basePoint i) : AddCommGrpCat)) :
      finiteNearbyStalkEquiv_zero i r (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i) x) =
      (TopCat.Presheaf.stalkFunctor (X := CompactBaseCat) AddCommGrpCat (FinitePoint.Charts.basePoint i)).map
        (FinitePoint.Specialization.nearbyUnit 0 i r) x := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  change ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i) x =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (FinitePoint.Charts.basePoint i)).map
      (finiteNearbyComparison i r)
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (FinitePoint.Charts.basePoint i)).map
        (FinitePoint.Specialization.nearbyUnit 0 i r) x)
  have h := ConcreteCategory.congr_hom (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
    (FinitePoint.Charts.basePoint i)).map (nearbyUnit_comp_finiteNearbyComparison i r)) x
  rw [Functor.map_comp] at h
  exact h.symm

/-- The nearby coordinates at `bᵢ`: `(j_* j^* Rʳ f_* ℤ)_{bᵢ} ≃ Hʳ(T⁴; ℤ)^{Cᵢ}`. -/
def finiteNearby_zero (i : Fin 2) (r : ℕ) :
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (ForwardPage.directImage 0 r) (FinitePoint.Charts.basePoint i) ≃+ FinitePoint.Cohomology.invariants i r :=
  (finiteNearbyStalkEquiv_zero i r).trans (FinitePoint.Specialization.nearbyCoordinates 0 i r)

private theorem finiteNearby_zero_stalkUnit (i : Fin 2) (r : ℕ)
    (x : (TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj (FinitePoint.Charts.basePoint i) : AddCommGrpCat)) :
    finiteNearby_zero i r (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i) x) =
      FinitePoint.Specialization.specialization 0 i r x := by
  change FinitePoint.Specialization.nearbyCoordinates 0 i r
    (finiteNearbyStalkEquiv_zero i r (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i) x)) = _
  rw [finiteNearbyStalkEquiv_zero_unit]
  rfl

/-- The unit square at `bᵢ`, equation (7): nearby coordinates of the stalk unit are the covering
pullback of the finite-point evaluation. -/
theorem finiteUnitSquare_zero (i : Fin 2) (r : ℕ)
      (x : (TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj (FinitePoint.Charts.basePoint i) : AddCommGrpCat)) :
      (finiteNearby_zero i r (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i) x)).val =
      FinitePoint.Cohomology.coverPullback i r (finiteEvaluation_zero i r x) := by
  rw [finiteNearby_zero_stalkUnit]
  exact FinitePoint.Specialization.specialization_square 0 i r x

/-- The stalk unit at `bᵢ` is injective. -/
theorem finiteUnit_zero_injective (i : Fin 2) (r : ℕ) :
      Function.Injective (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i)) := by
  intro x y h
  apply FinitePoint.Specialization.specialization_injective 0 i r
  rw [← finiteNearby_zero_stalkUnit, ← finiteNearby_zero_stalkUnit]
  exact congrArg _ h

/-- The image of the specialization is the image of the covering pullback in the invariants. -/
private theorem specialization_range_eq (i : Fin 2) (r : ℕ) :
    (FinitePoint.Specialization.specialization 0 i r).range =
      (FinitePoint.Cohomology.imageInvariants i r).toAddSubgroup := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨FinitePoint.Specialization.epsilon 0 i r x,
      (FinitePoint.Specialization.specialization_square 0 i r x).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := (FinitePoint.Specialization.epsilon 0 i r).surjective c
    exact ⟨x, Subtype.ext ((FinitePoint.Specialization.specialization_square 0 i r x).trans hc)⟩

/-- The cokernel of the stalk unit is the cokernel of the covering pullback in the invariants. -/
private def finiteCokernelEquiv (i : Fin 2) (r : ℕ) :
    ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (ForwardPage.directImage 0 r) (FinitePoint.Charts.basePoint i)) ⧸
      (ForwardPage.stalkUnit 0 r (FinitePoint.Charts.basePoint i)).hom.range) ≃+
      (FinitePoint.Cohomology.invariants i r ⧸ (FinitePoint.Cohomology.imageInvariants i r).toAddSubgroup) :=
  QuotientAddGroup.congr _ _ (finiteNearby_zero i r) (by
    rw [← specialization_range_eq, AddMonoidHom.map_range]
    congr 1
    ext x
    exact congrArg Subtype.val (finiteNearby_zero_stalkUnit i r x))

/-- The cokernel orders `(3, 1, 1, 3)` and `(4, 2, 2, 4)` of the stalk units in degrees `1, …, 4`. -/
theorem finiteUnit_zero_cokernel (i : Fin 2) (b : Fin 4) :
      Nat.card ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
        (ForwardPage.directImage 0 (b.val + 1)) (FinitePoint.Charts.basePoint i)) ⧸
        (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range) =
      (![![3, 1, 1, 3], ![4, 2, 2, 4]] : Fin 2 → Fin 4 → ℕ) i b := by
  rw [Nat.card_congr (finiteCokernelEquiv i (b.val + 1)).toEquiv]
  change Nat.card (FinitePoint.Cohomology.invariants i (b.val + 1) ⧸ FinitePoint.Cohomology.imageInvariants i (b.val + 1)) = _
  fin_cases b
  · rw [FinitePoint.Cohomology.index_N35_1]; fin_cases i <;> rfl
  · rw [FinitePoint.Cohomology.index_N35_2]; fin_cases i <;> rfl
  · rw [FinitePoint.Cohomology.index_N35_3]; fin_cases i <;> rfl
  · rw [FinitePoint.Cohomology.index_N35_4]; fin_cases i <;> rfl

/-- The finite-point stalks of `Rʳ f_* ℤ` vanish above degree four. -/
theorem finiteStalk_zero_above_four (i : Fin 2) (r : ℕ) (hr : 4 < r) :
      Subsingleton ((TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj (FinitePoint.Charts.basePoint i) : AddCommGrpCat)) :=
  have := FinitePoint.Cohomology.cohomology_vanishing_N11 i r hr
  (finiteEvaluation_zero i r).injective.subsingleton


/-- Three restrictions returning to the same open compose to the identity. -/
private theorem map_map_map_self {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X)
    {A B C : Opens X} (f₁ : op A ⟶ op B) (f₂ : op B ⟶ op C) (f₃ : op C ⟶ op A)
    (g : F.obj (op A)) : F.map f₃ (F.map f₂ (F.map f₁ g)) = g := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, show f₁ ≫ f₂ ≫ f₃ = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  rfl

/-- The nearby global coordinate is the regular coordinate of the same section. -/
private theorem nearbyGlobalCoordinate_eq (b : Fin 3)
    (g : ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 (b.val + 1))).obj.obj (op ⊤)) :
    ForwardPage.nearbyGlobalCoordinate 0 b g = regularSectionsEquivInt 0 b g := by
  unfold ForwardPage.nearbyGlobalCoordinate
  simp only [AddEquiv.trans_apply]
  congr 1
  change ((ForwardPage.directImage 0 (b.val + 1)).obj.mapIso (eqToIso (congrArg op
      (TopCat.Sheaf.OpenRestriction.openImage_top regularOpen)))).inv
    (((ForwardPage.directImage 0 (b.val + 1)).obj.mapIso (eqToIso _)).hom
      ((TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso regularOpen
        (ForwardPage.directImage 0 (b.val + 1)) ⊤).hom g)) = g
  rw [TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom]
  exact map_map_map_self (ForwardPage.directImage 0 (b.val + 1)).presheaf _ _ _ g


/-- Two restrictions compose to a restriction. -/
private theorem map_map_eq_map {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X)
    {A B C : Opens X} (f₁ : op A ⟶ op B) (f₂ : op B ⟶ op C) (f₃ : op A ⟶ op C)
    (g : F.obj (op A)) : F.map f₂ (F.map f₁ g) = F.map f₃ g := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subsingleton.elim (f₁ ≫ f₂) f₃]

/-- Through the comparison, the germ at `bᵢ` of a nearby section over `B` is the germ of its
restriction to any punctured cone disc. -/
private theorem finiteNearbyStalkEquiv_zero_germ_top (i : Fin 2) (r : ℕ)
    (d : FinitePoint.Charts.Radius i)
    (g : ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 r)).obj.obj (op ⊤)) :
    finiteNearbyStalkEquiv_zero i r
      (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
        (ForwardPage.directImage 0 r)).presheaf.germ ⊤ (FinitePoint.Charts.basePoint i) (by trivial) g) =
      (FinitePoint.Specialization.nearbyPresheaf 0 i r).germ (FinitePoint.Charts.baseDisc i d)
        (FinitePoint.Charts.basePoint i) (FinitePoint.Charts.baseDisc_center i d)
        ((ForwardPage.directImage 0 r).obj.map
          (homOfLE (FinitePoint.Specialization.puncture_le_openImage_top i d)).op g) := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  change _ = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (FinitePoint.Charts.basePoint i)).map
    (finiteNearbyComparison i r) _
  refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).symm
  refine (TopCat.Presheaf.germ_res_apply _ (homOfLE (le_top :
    FinitePoint.Charts.baseDisc i d ≤ ⊤)) _ (FinitePoint.Charts.baseDisc_center i d) g).symm.trans ?_
  congr 1
  exact (map_map_eq_map (ForwardPage.directImage 0 r).presheaf _ _ _ g).symm

/-- The nearby integer germs at `bᵢ` in invariant coordinates: `n` times the regular generator. -/
theorem finiteIntegerGerm_zero (i : Fin 2) (b : Fin 3) (n : ℤ) :
      (finiteNearby_zero i (b.val + 1)
        (ForwardPage.nearbyIntegerGerm 0 b (FinitePoint.Charts.basePoint i) n)).val =
      n • FinitePoint.Specialization.regularGenerator b := by
  obtain ⟨d, -⟩ := FinitePoint.Charts.radius_cofinal i ⊤ trivial
  change (FinitePoint.Specialization.nearbyCoordinates 0 i (b.val + 1)
    (finiteNearbyStalkEquiv_zero i (b.val + 1) (((TopCat.Sheaf.OpenRestriction.nearbyExtension
      regularOpen).obj (ForwardPage.directImage 0 (b.val + 1))).presheaf.germ ⊤
        (FinitePoint.Charts.basePoint i) (by trivial)
          ((ForwardPage.nearbyGlobalCoordinate 0 b).symm n)))).val = _
  rw [finiteNearbyStalkEquiv_zero_germ_top i (b.val + 1) d,
    FinitePoint.Specialization.nearbyCoordinates_germ]
  have h := FinitePoint.Specialization.regularRestriction_square 0 i b d
    ((ForwardPage.nearbyGlobalCoordinate 0 b).symm n)
  refine h.trans ?_
  change (regularSectionsEquivInt 0 b ((ForwardPage.nearbyGlobalCoordinate 0 b).symm n)) •
    FinitePoint.Specialization.regularGenerator b = _
  rw [← nearbyGlobalCoordinate_eq, AddEquiv.apply_symm_apply]

private theorem span_toAddSubgroup {M : Type} [AddCommGroup M] (v : M) :
    (Submodule.span ℤ ({v} : Set M)).toAddSubgroup = AddSubgroup.zmultiples v := by
  rw [Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.zmultiples_eq_closure]

private theorem lineImage_of_span (i : Fin 2) (b : Fin 3) (c : ℤ)
    (h : LinearMap.range (FinitePoint.Cohomology.coverPullback i (b.val + 1)) ⊓
      Submodule.span ℤ {FinitePoint.Specialization.regularGenerator b} =
        Submodule.span ℤ {c • FinitePoint.Specialization.regularGenerator b}) :
    (FinitePoint.Cohomology.coverPullback i (b.val + 1)).toAddMonoidHom.range ⊓
      AddSubgroup.zmultiples (FinitePoint.Specialization.regularGenerator b) =
    AddSubgroup.zmultiples (c • FinitePoint.Specialization.regularGenerator b) := by
  rw [← span_toAddSubgroup (FinitePoint.Specialization.regularGenerator b),
    ← span_toAddSubgroup (c • FinitePoint.Specialization.regularGenerator b), ← h]
  ext x
  simp only [AddSubgroup.mem_inf, Submodule.mem_toAddSubgroup, Submodule.mem_inf,
    AddMonoidHom.mem_range, LinearMap.mem_range]
  rfl

/-- The integral line of the regular generator meets the image of the covering pullback in the
multiples of the common-line index `(3, 1, 1)`, respectively `(4, 2, 2)`. -/
theorem finiteLineImage_zero (i : Fin 2) (b : Fin 3) :
      (FinitePoint.Cohomology.coverPullback i (b.val + 1)).toAddMonoidHom.range ⊓
        AddSubgroup.zmultiples (FinitePoint.Specialization.regularGenerator b) =
      AddSubgroup.zmultiples
        (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) •
          FinitePoint.Specialization.regularGenerator b) := by
  apply lineImage_of_span
  have h0 : LinearMap.range (FinitePoint.Cohomology.coverPullback i 1) ⊓
      Submodule.span ℤ {FinitePoint.Specialization.regularGenerator 0} =
        Submodule.span ℤ {((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i 0) •
          FinitePoint.Specialization.regularGenerator 0} := by
    rw [FinitePoint.Specialization.regularGenerator_one,
      FinitePoint.Cohomology.line_intersection_N18e]
    fin_cases i <;> rfl
  have h1 : LinearMap.range (FinitePoint.Cohomology.coverPullback i 2) ⊓
      Submodule.span ℤ {FinitePoint.Specialization.regularGenerator 1} =
        Submodule.span ℤ {((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i 1) •
          FinitePoint.Specialization.regularGenerator 1} := by
    rw [FinitePoint.Specialization.regularGenerator_two,
      FinitePoint.Cohomology.line_intersection_N18f]
    fin_cases i <;> rfl
  have h2 : LinearMap.range (FinitePoint.Cohomology.coverPullback i 3) ⊓
      Submodule.span ℤ {FinitePoint.Specialization.regularGenerator 2} =
        Submodule.span ℤ {((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i 2) •
          FinitePoint.Specialization.regularGenerator 2} := by
    rw [FinitePoint.Specialization.regularGenerator_three,
      FinitePoint.Cohomology.line_intersection_N18g]
    fin_cases i <;> rfl
  fin_cases b
  · exact h0
  · exact h1
  · exact h2


private theorem regularGenerator_torsionFree (b : Fin 3) (n : ℤ)
    (h : n • FinitePoint.Specialization.regularGenerator b = 0) : n = 0 := by
  fin_cases b
  · rw [show FinitePoint.Specialization.regularGenerator ((fun i : Fin 3 => i) ⟨0, by omega⟩) =
      FinitePoint.Specialization.regularGenerator 0 from rfl,
      FinitePoint.Specialization.regularGenerator_one] at h
    exact FinitePoint.Specialization.gamma_torsionFree n h
  · rw [show FinitePoint.Specialization.regularGenerator ((fun i : Fin 3 => i) ⟨1, by omega⟩) =
      FinitePoint.Specialization.regularGenerator 1 from rfl,
      FinitePoint.Specialization.regularGenerator_two] at h
    exact FinitePoint.Specialization.q_torsionFree n h
  · rw [show FinitePoint.Specialization.regularGenerator ((fun i : Fin 3 => i) ⟨2, by omega⟩) =
      FinitePoint.Specialization.regularGenerator 2 from rfl,
      FinitePoint.Specialization.regularGenerator_three] at h
    exact FinitePoint.Specialization.h_torsionFree n h

/-- The class of the nearby integer germ with coordinate `n` in the cokernel of the stalk unit. -/
private def finiteCokernelGerm (i : Fin 2) (b : Fin 3) :
    ℤ →+ ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (ForwardPage.directImage 0 (b.val + 1)) (FinitePoint.Charts.basePoint i)) ⧸
      (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range) :=
  (QuotientAddGroup.mk' _).comp ((ConcreteCategory.hom
    (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 (b.val + 1))).presheaf.germ ⊤ (FinitePoint.Charts.basePoint i)
        (by trivial))).comp (ForwardPage.nearbyGlobalCoordinate 0 b).symm.toAddMonoidHom)

private theorem finiteCokernelGerm_apply (i : Fin 2) (b : Fin 3) (n : ℤ) :
    finiteCokernelGerm i b n =
      QuotientAddGroup.mk (ForwardPage.nearbyIntegerGerm 0 b (FinitePoint.Charts.basePoint i) n) :=
  rfl

private theorem finiteCokernelGerm_eq_zero_iff (i : Fin 2) (b : Fin 3) (n : ℤ) :
    finiteCokernelGerm i b n = 0 ↔
      ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b : ℤ) ∣ n := by
  rw [finiteCokernelGerm_apply, QuotientAddGroup.eq_zero_iff]
  have hmem : ∀ x, x ∈ (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range ↔
      (finiteNearby_zero i (b.val + 1) x).val ∈
        LinearMap.range (FinitePoint.Cohomology.coverPullback i (b.val + 1)) := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨finiteEvaluation_zero i (b.val + 1) y, (finiteUnitSquare_zero i (b.val + 1) y).symm⟩
    · intro hx
      have hx' : finiteNearby_zero i (b.val + 1) x ∈
          (FinitePoint.Specialization.specialization 0 i (b.val + 1)).range := by
        rw [specialization_range_eq]
        exact hx
      obtain ⟨y, hy⟩ := hx'
      refine ⟨y, (finiteNearby_zero i (b.val + 1)).injective ?_⟩
      exact (finiteNearby_zero_stalkUnit i (b.val + 1) y).trans hy
  rw [hmem, finiteIntegerGerm_zero]
  have hline := finiteLineImage_zero i b
  have hcast : ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b : ℤ) =
      (![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b := by
    fin_cases i <;> fin_cases b <;> rfl
  rw [hcast]
  constructor
  · intro hn
    have h2 : n • FinitePoint.Specialization.regularGenerator b ∈
        (FinitePoint.Cohomology.coverPullback i (b.val + 1)).toAddMonoidHom.range ⊓
          AddSubgroup.zmultiples (FinitePoint.Specialization.regularGenerator b) :=
      ⟨hn, ⟨n, rfl⟩⟩
    rw [hline] at h2
    obtain ⟨m, hm⟩ := h2
    simp only at hm
    refine ⟨m, ?_⟩
    have h3 : (n - (![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b * m) •
        FinitePoint.Specialization.regularGenerator b = 0 := by
      rw [sub_smul, ← hm, smul_smul, mul_comm, sub_self]
    have := regularGenerator_torsionFree b _ h3
    linarith
  · rintro ⟨m, rfl⟩
    have h2 : ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b * m) •
        FinitePoint.Specialization.regularGenerator b ∈
        AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) i b) •
          FinitePoint.Specialization.regularGenerator b) :=
      ⟨m, by simp only; rw [smul_smul, mul_comm]⟩
    rw [← hline] at h2
    exact h2.1

private instance finiteCokernelOrder_neZero (i : Fin 2) (b : Fin 3) :
    NeZero ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b) :=
  ⟨by fin_cases i <;> fin_cases b <;> decide⟩

private theorem finiteCokernel_card (i : Fin 2) (b : Fin 3) :
    Nat.card ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (ForwardPage.directImage 0 (b.val + 1)) (FinitePoint.Charts.basePoint i)) ⧸
      (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range) =
      (![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b := by
  have h := finiteUnit_zero_cokernel i b.castSucc
  refine h.trans ?_
  fin_cases i <;> fin_cases b <;> rfl

private theorem finiteCokernelLift_bijective (i : Fin 2) (b : Fin 3) :
    Function.Bijective (ZMod.lift ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b)
      ⟨finiteCokernelGerm i b, (finiteCokernelGerm_eq_zero_iff i b _).mpr dvd_rfl⟩) := by
  have hinj : Function.Injective (ZMod.lift ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b)
      ⟨finiteCokernelGerm i b, (finiteCokernelGerm_eq_zero_iff i b _).mpr dvd_rfl⟩) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n _).mpr ((finiteCokernelGerm_eq_zero_iff i b n).mp hx)
  have : Finite ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (ForwardPage.directImage 0 (b.val + 1)) (FinitePoint.Charts.basePoint i)) ⧸
      (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range) :=
    Nat.finite_of_card_ne_zero (by rw [finiteCokernel_card]; exact NeZero.ne _)
  refine hinj.bijective_of_nat_card_le ?_
  rw [finiteCokernel_card, Nat.card_zmod]

/-- The cokernel of the stalk unit in degrees `1, 2, 3` is `ℤ/(3, 1, 1)`, respectively
`ℤ/(4, 2, 2)`, in the coordinate of the nearby integer germs. -/
def finiteCokernelCoordinate_zero (i : Fin 2) (b : Fin 3) :
      ((TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (ForwardPage.directImage 0 (b.val + 1)) (FinitePoint.Charts.basePoint i)) ⧸
      (ForwardPage.stalkUnit 0 (b.val + 1) (FinitePoint.Charts.basePoint i)).hom.range) ≃+ ZMod ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b) :=
  (AddEquiv.ofBijective _ (finiteCokernelLift_bijective i b)).symm

/-- The cokernel coordinate of the class of the nearby integer germ `n` is `n`. -/
theorem finiteCokernelCoordinate_zero_germ
      (i : Fin 2) (b : Fin 3) (n : ℤ) :
      finiteCokernelCoordinate_zero i b
        (QuotientAddGroup.mk (ForwardPage.nearbyIntegerGerm 0 b (FinitePoint.Charts.basePoint i) n)) =
      (n : ZMod ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℕ) i b)) := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  rw [AddEquiv.ofBijective_apply, ZMod.lift_coe]
  rfl

/-! ### The cusp at framing zero (textbook P020, P021a) -/

/-- The unit `F → j_* j^* F` of an open `U` on sections over `V` is the restriction to `V ∩ U`. -/
private theorem nearbyRestrictionUnit_app_eq_map {X : TopCat.{0}} (U : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (V : Opens X)
    (c : op V ⟶ op ((TopCat.Sheaf.OpenRestriction.openImage U).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen U V))) :
    ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F).hom.app (op V) =
      F.presheaf.map c := by
  have h := TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom
    U F V
  rw [TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom] at h
  have e : (TopCat.Sheaf.OpenRestriction.openImage U).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen U V) = V ⊓ U :=
    TopologicalSpace.Opens.functor_map_eq_inf U V
  exact eq_map_of_comp_map_eq F.presheaf _ _ (eqToHom (congrArg op e).symm) _ h c

/-- For opens `U ≤ P`, restriction `Γ(V ∩ P) → Γ(V ∩ U)` compares the two nearby extensions. -/
private def nearbyExtensionComparison {X : TopCat.{0}} {U P : Opens X} (hUP : U ≤ P)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension P).obj F).presheaf ⟶
      ((TopCat.Sheaf.OpenRestriction.nearbyExtension U).obj F).presheaf where
  app V := F.presheaf.map (homOfLE (by
    have eU : (TopCat.Sheaf.OpenRestriction.openImage U).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen U V.unop) = V.unop ⊓ U :=
      TopologicalSpace.Opens.functor_map_eq_inf U V.unop
    have eP : (TopCat.Sheaf.OpenRestriction.openImage P).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen P V.unop) = V.unop ⊓ P :=
      TopologicalSpace.Opens.functor_map_eq_inf P V.unop
    show (TopCat.Sheaf.OpenRestriction.openImage U).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen U V.unop) ≤
      (TopCat.Sheaf.OpenRestriction.openImage P).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen P V.unop)
    rw [eU, eP]
    exact inf_le_inf_left _ hUP)).op
  naturality V W f := by
    change F.presheaf.map _ ≫ F.presheaf.map _ = F.presheaf.map _ ≫ F.presheaf.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg F.presheaf.map (Subsingleton.elim _ _)

private theorem nearbyRestrictionUnit_comp_comparison {X : TopCat.{0}} {U P : Opens X}
    (hUP : U ≤ P) (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit P).app F).hom ≫
      nearbyExtensionComparison hUP F =
      ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit U).app F).hom := by
  ext V : 2
  change ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit P).app F).hom.app V ≫
    F.presheaf.map _ = _
  rw [nearbyRestrictionUnit_app_eq_map P F V.unop (homOfLE (by
      have eP : (TopCat.Sheaf.OpenRestriction.openImage P).obj
          (TopCat.Sheaf.OpenRestriction.preimageOpen P V.unop) = V.unop ⊓ P :=
        TopologicalSpace.Opens.functor_map_eq_inf P V.unop
      rw [eP]; exact inf_le_left)).op,
    nearbyRestrictionUnit_app_eq_map U F V.unop (homOfLE (by
      have eU : (TopCat.Sheaf.OpenRestriction.openImage U).obj
          (TopCat.Sheaf.OpenRestriction.preimageOpen U V.unop) = V.unop ⊓ U :=
        TopologicalSpace.Opens.functor_map_eq_inf U V.unop
      rw [eU]; exact inf_le_left)).op]
  exact (F.presheaf.map_comp _ _).symm.trans (congrArg F.presheaf.map (Subsingleton.elim _ _))

private theorem regularOpen_le_nativePuncturedBase : regularOpen ≤ CuspFibre.nativePuncturedBase :=
  fun _ hy h => cuspPoint_notMem_regularOpen (h ▸ hy)

/-- The complement of the two cone points, an open neighbourhood of the cusp. -/
private def coneComplement : Opens CompactBaseCat :=
  ⟨({FinitePoint.Charts.basePoint 0, FinitePoint.Charts.basePoint 1} : Set CompactBase)ᶜ,
    (Set.toFinite _).isClosed.isOpen_compl⟩

private theorem cusp_mem_coneComplement : cuspPoint ∈ coneComplement := by
  rintro (h | h)
  · exact (nativePuncturedBaseData.2.1.ne (show (0 : Fin 3) ≠ 1 by decide)) h
  · exact (nativePuncturedBaseData.2.1.ne (show (0 : Fin 3) ≠ 2 by decide)) h

private theorem nearbyExtensionComparison_cusp_bijective (r : ℕ) (V : Opens CompactBaseCat)
    (hV : V ≤ coneComplement) :
    Function.Bijective ((nearbyExtensionComparison regularOpen_le_nativePuncturedBase
      (ForwardPage.directImage 0 r)).app (op V)) := by
  have eU : (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V) = V ⊓ regularOpen :=
    TopologicalSpace.Opens.functor_map_eq_inf regularOpen V
  have eP : (TopCat.Sheaf.OpenRestriction.openImage CuspFibre.nativePuncturedBase).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen CuspFibre.nativePuncturedBase V) =
        V ⊓ CuspFibre.nativePuncturedBase :=
    TopologicalSpace.Opens.functor_map_eq_inf CuspFibre.nativePuncturedBase V
  have hle : (TopCat.Sheaf.OpenRestriction.openImage CuspFibre.nativePuncturedBase).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen CuspFibre.nativePuncturedBase V) ≤
      (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V) := by
    rw [eU, eP]
    rintro y ⟨hyV, hyP⟩
    refine ⟨hyV, ?_⟩
    by_contra hyU
    obtain ⟨j, rfl⟩ := (nativePuncturedBaseData.2.2 y).1 hyU
    fin_cases j
    · exact hyP rfl
    · exact hV hyV (Or.inl rfl)
    · exact hV hyV (Or.inr rfl)
  have hle' : (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj
      (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen V) ≤
      (TopCat.Sheaf.OpenRestriction.openImage CuspFibre.nativePuncturedBase).obj
        (TopCat.Sheaf.OpenRestriction.preimageOpen CuspFibre.nativePuncturedBase V) := by
    rw [eU, eP]; exact inf_le_inf_left _ regularOpen_le_nativePuncturedBase
  have : IsIso (homOfLE hle').op :=
    ⟨(homOfLE hle).op, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstanceAs (IsIso ((ForwardPage.directImage 0 r).presheaf.map (homOfLE hle').op)))

/-- The cusp evaluation `(Rʳ f_* ℤ)_∞ ≃ Hʳ(W; ℤ)` at framing zero. -/
def cuspEvaluation_zero (r : ℕ) :
      (TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj cuspPoint : AddCommGrpCat) ≃+ _root_.Center.Native.CuspFibre.Cohomology r :=
  CuspFibre.nativeStalkEquivAll 0 r

/-- Near the cusp `B° = B ∖ {∞, b₁, b₂}` and `B ∖ {∞}` have the same traces, so the two nearby
extensions have the same stalk at the cusp. -/
def cuspNearbyStalkEquiv_zero (b : Fin 5) :
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (ForwardPage.directImage 0 b.val) cuspPoint ≃+
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk CuspFibre.nativePuncturedBase
        (ForwardPage.directImage 0 b.val) cuspPoint :=
  (AddEquiv.ofBijective ((TopCat.Presheaf.stalkFunctor (X := CompactBaseCat) AddCommGrpCat.{0} cuspPoint).map
    (nearbyExtensionComparison regularOpen_le_nativePuncturedBase
      (ForwardPage.directImage 0 b.val))).hom
    (stalkFunctor_map_bijective_of_cofinal _ cuspPoint fun V hV =>
      ⟨V ⊓ coneComplement, inf_le_left, ⟨hV, cusp_mem_coneComplement⟩,
        nearbyExtensionComparison_cusp_bijective b.val _ inf_le_right⟩)).symm

/-- The comparison carries the stalk unit of `B°` to that of `B ∖ {∞}`. -/
theorem cuspNearbyStalkEquiv_zero_unit (b : Fin 5)
      (x : (TopCat.Presheaf.stalk (ForwardPage.directImage 0 b.val).obj cuspPoint : AddCommGrpCat)) :
      cuspNearbyStalkEquiv_zero b (ForwardPage.stalkUnit 0 b.val cuspPoint x) =
      TopCat.Sheaf.OpenRestriction.nearbyStalkUnit CuspFibre.nativePuncturedBase
        (ForwardPage.directImage 0 b.val) cuspPoint x := by
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  have h := ConcreteCategory.congr_hom (congrArg (TopCat.Presheaf.stalkFunctor (X := CompactBaseCat) AddCommGrpCat.{0}
    cuspPoint).map (nearbyRestrictionUnit_comp_comparison regularOpen_le_nativePuncturedBase
      (ForwardPage.directImage 0 b.val))) x
  rw [Functor.map_comp] at h
  exact h.symm

/-- The nearby coordinates at the cusp: `(j_* j^* Rᵇ f_* ℤ)_∞ ≃ (∧ᵇ ℤ⁴)^{T₀}`. -/
def cuspNearby_zero (b : Fin 5) :
      TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (ForwardPage.directImage 0 b.val) cuspPoint ≃+ _root_.Center.Native.CuspFibre.Invariants b :=
  (cuspNearbyStalkEquiv_zero b).trans (CuspFibre.nativeNearbyCoordinates 0 b)

/-- The unit square at the cusp: nearby coordinates of the stalk unit are the native
specialization of the cusp evaluation. -/
theorem cuspUnitSquare_zero (b : Fin 5)
      (x : (TopCat.Presheaf.stalk (ForwardPage.directImage 0 b.val).obj cuspPoint : AddCommGrpCat)) :
      cuspNearby_zero b (ForwardPage.stalkUnit 0 b.val cuspPoint x) =
      _root_.Center.Native.CuspFibre.nativeSpecialization b (cuspEvaluation_zero b.val x) := by
  change CuspFibre.nativeNearbyCoordinates 0 b
    (cuspNearbyStalkEquiv_zero b (ForwardPage.stalkUnit 0 b.val cuspPoint x)) = _
  rw [cuspNearbyStalkEquiv_zero_unit]
  exact CuspFibre.nativeNearbyUnit_eq_specialization 0 b x

/-- The stalk unit at the cusp is bijective in degrees `0, …, 4`. -/
theorem cuspUnit_zero_bijective (b : Fin 5) :
      Function.Bijective (ForwardPage.stalkUnit 0 b.val cuspPoint) := by
  have h : ⇑(ConcreteCategory.hom (ForwardPage.stalkUnit 0 b.val cuspPoint)) =
      (cuspNearby_zero b).symm ∘ (CuspFibre.nativeSpecialization b) ∘ (cuspEvaluation_zero b.val) := by
    funext x
    apply (cuspNearby_zero b).injective
    rw [Function.comp_apply, Function.comp_apply, AddEquiv.apply_symm_apply]
    exact cuspUnitSquare_zero b x
  rw [h]
  exact (cuspNearby_zero b).symm.bijective.comp
    ((CuspFibre.nativeSpecialization b).bijective.comp (cuspEvaluation_zero b.val).bijective)

/-- The cusp stalks of `Rʳ f_* ℤ` vanish above degree four. -/
theorem cuspStalk_zero_above_four (r : ℕ) (hr : 4 < r) :
      Subsingleton ((TopCat.Presheaf.stalk (ForwardPage.directImage 0 r).obj cuspPoint : AddCommGrpCat)) := by
  have := CuspFibre.nativeModelHypotheses
  have h0 : Geometry.Toric.A2.fibreRank r = 0 := by
    unfold Geometry.Toric.A2.fibreRank
    split_ifs <;> omega
  have : Subsingleton (Fin (Geometry.Toric.A2.fibreRank r) → ℤ) := by
    rw [h0]; infer_instance
  have : Subsingleton (Geometry.Toric.A2.Hco Geometry.Toric.A2.W r) :=
    (Geometry.Toric.A2.fibreCohomologyCoordinates r).injective.subsingleton
  have : Subsingleton (_root_.Center.Native.CuspFibre.Cohomology r) :=
    (Geometry.Toric.A2.homeomorphPullbackEquiv CuspFibre.nativeFibreEquiv r).injective.subsingleton
  exact (cuspEvaluation_zero r).injective.subsingleton

/-- The nearby integer germs at the cusp are the multiples of the germ of coordinate `1`. -/
theorem cuspIntegerGerm_zero (b : Fin 3) (n : ℤ) :
      (cuspNearby_zero ⟨b.val + 1, by omega⟩ (ForwardPage.nearbyIntegerGerm 0 b cuspPoint n)).val =
      n • (cuspNearby_zero ⟨b.val + 1, by omega⟩ (ForwardPage.nearbyIntegerGerm 0 b cuspPoint 1)).val := by
  have h : ForwardPage.nearbyIntegerGerm 0 b cuspPoint n =
      n • ForwardPage.nearbyIntegerGerm 0 b cuspPoint 1 := by
    change (ConcreteCategory.hom (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 (b.val + 1))).presheaf.germ ⊤ cuspPoint (by trivial)))
        ((ForwardPage.nearbyGlobalCoordinate 0 b).symm n) =
      n • (ConcreteCategory.hom (((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 (b.val + 1))).presheaf.germ ⊤ cuspPoint (by trivial)))
        ((ForwardPage.nearbyGlobalCoordinate 0 b).symm 1)
    rw [← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  rw [h, map_zsmul]
  rfl


/-- Restriction of a section of a principal-cover local system, evaluated at a lifted point. -/
private theorem localSystem_map_apply {E X M G : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G E] [AddCommGroup M] [DistribMulAction G M] (p : E → X)
    (hp : IsQuotientCoveringMap p G) {V W : Opens X} (h : W ≤ V)
    (t : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.obj (op V))
    (e : PrincipalCoverLocalSystem.LiftedOpen p W) :
    (ConcreteCategory.hom ((PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.map
      (homOfLE h).op) t).1 e = t.1 ⟨e.1, h e.2⟩ :=
  rfl

/-- A global section of the local system of a principal cover with connected total space that
vanishes on a nonempty open vanishes. -/
private theorem localSystem_eq_zero_of_restrict {E X M G : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G E] [AddCommGroup M] [DistribMulAction G M] (p : E → X)
    (hp : IsQuotientCoveringMap p G) [ConnectedSpace E] (W : Opens X) (w : W)
    (t : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.obj (op ⊤))
    (h : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.map
      (homOfLE (le_top : W ≤ ⊤)).op t = 0) : t = 0 := by
  obtain ⟨e, he⟩ := hp.surjective w.1
  have h1 := congrArg (fun u : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.obj (op W) =>
    u.1 ⟨e, by rw [he]; exact w.2⟩) h
  simp only at h1
  rw [localSystem_map_apply] at h1
  have hconn : ConnectedSpace (PrincipalCoverLocalSystem.LiftedOpen p (⊤ : Opens X)) :=
    (show Function.Surjective (fun e : E =>
        (⟨e, trivial⟩ : PrincipalCoverLocalSystem.LiftedOpen p (⊤ : Opens X)))
      from fun e => ⟨e.1, rfl⟩).connectedSpace (continuous_id.subtype_mk _)
  apply Subtype.ext
  apply LocallyConstant.ext
  intro e'
  rw [t.1.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ e')
    (Set.mem_univ ⟨e, trivial⟩)]
  exact h1

/-- A global section of `Rⁿ⁺¹ f_* ℤ|_{B°}` vanishing on a nonempty open vanishes: it is an
equivariant locally constant function on the connected regular locus. -/
private theorem regularSection_eq_zero_of_restrict (n : ℕ) (W : Opens regularOpen) (w : W)
    (s : (RegularSheaf 0 n).obj.obj (op ⊤))
    (h : (RegularSheaf 0 n).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = 0) : s = 0 := by
  let θ := regularSheafIso 0 n
  have hnat := ConcreteCategory.congr_hom (θ.hom.hom.naturality (homOfLE (le_top : W ≤ ⊤)).op) s
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [h, map_zero] at hnat
  have hall : θ.hom.hom.app (op ⊤) s = 0 :=
    localSystem_eq_zero_of_restrict regularMkOpen isQuotientCoveringMap_regularMkOpen W w _ hnat.symm
  have hinj : Function.Injective (θ.hom.hom.app (op ⊤)) :=
    (((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of regularOpen)).mapIso θ).app
      (op ⊤)).addCommGroupIsoToAddEquiv.injective
  exact hinj (hall.trans (map_zero _).symm)

/-- The germ at the cusp of the nearby section with coordinate `1` is not zero. -/
private theorem cuspIntegerGerm_one_ne_zero (b : Fin 3) :
    ForwardPage.nearbyIntegerGerm 0 b cuspPoint 1 ≠ 0 := by
  intro h0
  obtain ⟨V, hV, hVD, hres⟩ := germ_eq_zero_res
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj
      (ForwardPage.directImage 0 (b.val + 1))) (by trivial) _ h0
  obtain ⟨ρ, hρ, hρV⟩ := nativeRadialDisc_cofinal 0 V hV
  have hres' := res_eq_zero_of_le _ hVD hρV _ hres
  have hs := regularSection_eq_zero_of_restrict b.val
    (TopCat.Sheaf.OpenRestriction.preimageOpen regularOpen (nativeRadialDisc 0 ρ))
    (radialPoint 0 ρ hρ) ((ForwardPage.nearbyGlobalCoordinate 0 b).symm 1) hres'
  have h1 := nearbyGlobalCoordinate_eq b ((ForwardPage.nearbyGlobalCoordinate 0 b).symm 1)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [hs, map_zero] at h1
  exact one_ne_zero h1

/-- The multiples of the germ of coordinate `1` at the cusp are distinct. -/
theorem cuspIntegerGerm_zero_injective (b : Fin 3) :
      Function.Injective (fun n : ℤ =>
        n • cuspNearby_zero ⟨b.val + 1, by omega⟩ (ForwardPage.nearbyIntegerGerm 0 b cuspPoint 1)) := by
  intro n m hnm
  have hv : (cuspNearby_zero ⟨b.val + 1, by omega⟩ (ForwardPage.nearbyIntegerGerm 0 b cuspPoint 1)).val ≠ 0 := by
    intro hv
    apply cuspIntegerGerm_one_ne_zero b
    apply (cuspNearby_zero ⟨b.val + 1, by omega⟩).injective
    rw [map_zero]
    exact Subtype.ext hv
  have h := congrArg Subtype.val hnm
  simp only [AddSubgroup.coe_zsmul] at h
  exact smul_left_injective ℤ hv h

end Center.Native.Homology
