/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.PeriodConvention
import Center.Native.HomologyTopology

/-!
# The native marking data of the homology receipts

The regular open `B° ⊆ B = ℍ/Γ ∪ {cusp}` of the native projection, its three punctures, the
marked base point and the marked traversal group, and the inverse images of open sets of the
base in the zero member `X₀`, as used by the Leray page of the projection `X₀ → B`
(textbook P018b).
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
