# C6 Stage 6 — actual supplier signatures at 75971594

Method: every backquoted name of the `dependencies` fields (exact external APIs and the complete
elaborated public-type inventory) of the 22 C6 records, minus the 168 C6 own outputs, as `#check @name`
against this head (`import Lib`, `import Center`, `import W4W1.NativeCircuit` and, directly, the six C5
modules `Center.Native.Complex.{CuspTopology,NaturalCusp,CuspIntegralPlane,CuspBase,ClosedCuspEnd,CuspObstruction}`
whose imports in `Center.lean` sat inside its module docstring at this head; fixed since). 587 names checked; 568 resolve;
17 are C5-tail supplier waits (listed in the receipt); 2 tokens of the fields are not declarations
(`W4W1.NativeCircuit`, a module; `a176d42d…`, a commit hash).

Verbatim `#check` output (unknown-identifier lines shortened to the name):

```text
@AddCircle : {𝕜 : Type u_1} → [AddCommGroup 𝕜] → 𝕜 → Type u_1
AddCommGroup : Type u_1 → Type u_1
@AddCommGroup.toAddCommMonoid : {G : Type u_1} → [self : AddCommGroup G] → AddCommMonoid G
@AddCommGroup.toAddGroup : {G : Type u_1} → [self : AddCommGroup G] → AddGroup G
@AddCommGroup.toDivisionAddCommMonoid : {G : Type u_1} → [AddCommGroup G] → SubtractionCommMonoid G
@AddCommMagma.toAdd : {G : Type u_1} → [self : AddCommMagma G] → Add G
@AddCommMonoid.toAddCommSemigroup : {M : Type u_1} → [self : AddCommMonoid M] → AddCommSemigroup M
@AddCommMonoidWithOne.toAddMonoidWithOne : {R : Type u_1} → [self : AddCommMonoidWithOne R] → AddMonoidWithOne R
@AddCommSemigroup.toAddCommMagma : {G : Type u_1} → [self : AddCommSemigroup G] → AddCommMagma G
@AddGroup.toSubNegMonoid : {A : Type u_1} → [self : AddGroup A] → SubNegMonoid A
@AddGroupWithOne.toAddGroup : {R : Type u_1} → [self : AddGroupWithOne R] → AddGroup R
@AddMonoid.toAddZeroClass : {M : Type u_1} → [self : AddMonoid M] → AddZeroClass M
AddMonoidHom : (M : Type u_1) → (N : Type u_2) → [AddZero M] → [AddZero N] → Type (max u_1 u_2)
@AddMonoidHom.instFunLike : {M : Type u_1} →
  {N : Type u_2} → [inst : AddZero M] → [inst_1 : AddZero N] → FunLike (M →+ N) M N
@AddMonoidWithOne.toNatCast : {R : Type u_1} → [self : AddMonoidWithOne R] → NatCast R
@AddMonoidWithOne.toOne : {R : Type u_1} → [self : AddMonoidWithOne R] → One R
@AddSubgroup.zmultiples : {G : Type u_1} → [inst : AddGroup G] → G → AddSubgroup G
@AddTorsor.nonempty : ∀ {G : outParam (Type u_1)} {P : Type u_2} {inst : AddGroup G} [self : AddTorsor G P], Nonempty P
@AddZero.toZero : {M : Type u_1} → [self : AddZero M] → Zero M
@AddZeroClass.toAddZero : {M : Type u_1} → [self : AddZeroClass M] → AddZero M
@Algebra.toSMul : {R : Type u_1} →
  {A : Type u_2} → {inst : CommSemiring R} → {inst_1 : Semiring A} → [self : Algebra R A] → SMul R A
AnalyticOnNhd : (𝕜 : Type u_1) →
  {E : Type u_2} →
    {F : Type u_3} →
      [inst : NontriviallyNormedField 𝕜] →
        [inst_1 : NormedAddCommGroup E] →
          [NormedSpace 𝕜 E] → [inst_3 : NormedAddCommGroup F] → [NormedSpace 𝕜 F] → (E → F) → Set E → Prop
And : Prop → Prop → Prop
false : Bool
Center.Native.AnalyticRealization : Center.Native.ClosedCenter → Type
@Center.Native.AnalyticRealization.chartedSpace : {X : Center.Native.ClosedCenter} →
  Center.Native.AnalyticRealization X → ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)
@Center.Native.AnalyticRealization.mk : {X : Center.Native.ClosedCenter} →
  [chartedSpace : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)] →
    [isManifold : IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 (X.Space 0)] →
      Center.Native.AnalyticRealization X
Center.Native.BaseOrbifold : Type
Center.Native.B₀ : Matrix (Fin 2) (Fin 2) ℤ
Center.Native.ClosedCenter.Model : Center.Native.ClosedCenter → Type
Center.Native.ClosedCenter.Space : Center.Native.ClosedCenter → ℤ → Type
Center.Native.ClosedCenter.chartedSpace : (self : Center.Native.ClosedCenter) → ChartedSpace self.Model (self.Space 0)
Center.Native.ClosedCenter.normedAddCommGroup : (self : Center.Native.ClosedCenter) → NormedAddCommGroup self.Model
Center.Native.ClosedCenter.normedSpace : (self : Center.Native.ClosedCenter) → NormedSpace ℝ self.Model
Center.Native.ClosedCenter.topologicalSpace : (self : Center.Native.ClosedCenter) →
  (ℓ : ℤ) → TopologicalSpace (self.Space ℓ)
Center.Native.Collar : Set ℝ
Center.Native.CompactBase : Type
Center.Native.Complex.AdmissibleConstant : ℂ → Prop
@Center.Native.Complex.C5CorrectedFilling.Space : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.C5CorrectedFilling c hc → Type
@Center.Native.Complex.C5CorrectedFilling.atlas : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → ComplexGeometry.Atlas (Fin 3 → ℂ) self.Space
@Center.Native.Complex.C5CorrectedFilling.height : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → self.Space → ↑(Metric.ball 0 self.radius)
@Center.Native.Complex.C5CorrectedFilling.radius : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.C5CorrectedFilling c hc → ℝ
@Center.Native.Complex.C5CorrectedFilling.topology : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → TopologicalSpace self.Space
MISSING: `Center.Native.Complex.CuspFilling.NativeAttachment`
MISSING: `Center.Native.Complex.CuspFilling.NativeAttachment.filling`
MISSING: `Center.Native.Complex.CuspFilling.NativeAttachment.map`
MISSING: `Center.Native.Complex.CuspFilling.NativeAttachment.projection`
MISSING: `Center.Native.Complex.CuspFilling.NativeAttachment.radius`
MISSING: `Center.Native.Complex.CuspFilling.NativeFilledComparison`
MISSING: `Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus`
MISSING: `Center.Native.Complex.CuspFilling.NativeFilledComparison.attachment`
MISSING: `Center.Native.Complex.CuspFilling.NativeFilledComparison.comparison`
MISSING: `Center.Native.Complex.CuspFilling.commonHeightCollarRadius`
MISSING: `Center.Native.Complex.CuspFilling.commonHeightRadius`
MISSING: `Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit`
MISSING: `Center.Native.Complex.CuspFilling.commonHeightScalar_exists`
Center.Native.Complex.CuspFilling.compactBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.CompactBase
Center.Native.Complex.CuspFilling.compactBase_compatibility : ComplexGeometry.Bihol
    Center.Native.Complex.CuspFilling.compactBaseAtlas.charts inferInstance
    Center.Native.Complex.CuspFilling.compactBaseSphere ∧
  ComplexGeometry.Hol Center.Native.Complex.coarseBaseAtlas.charts
      Center.Native.Complex.CuspFilling.compactBaseAtlas.charts OnePoint.some ∧
    ∃ q,
      Center.Native.cuspPoint ∈ q.source ∧
        ↑q Center.Native.cuspPoint = 0 ∧
          ComplexGeometry.HolOn Center.Native.Complex.CuspFilling.compactBaseAtlas.charts ComplexGeometry.complexCharts
              (↑q) q.source ∧
            ComplexGeometry.HolOn ComplexGeometry.complexCharts
                Center.Native.Complex.CuspFilling.compactBaseAtlas.charts (↑q.symm) q.target ∧
              ∃ Y,
                ∀ (z : UpperHalfPlane),
                  Y < (Center.Native.Complex.cuspParameter z).im →
                    ↑(Center.Native.baseMk z) ∈ q.source ∧
                      ↑q ↑(Center.Native.baseMk z) = Center.Native.Complex.cuspExponential z
Center.Native.Complex.CuspFilling.compact_closed_native_end : CompactSpace Center.Native.MappingTorus ∧
  Topology.IsOpenEmbedding Center.Native.toricCuspCap.cuspEnd ∧
    (∀ (d : ℝ), 0 < d → d ≤ 1 / 2 → IsClosed (Center.Native.toricCuspCap.cuspEnd '' {q | ↑q.2 ≤ d})) ∧
      ∀ (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
        Center.Native.baseProjection (Center.Native.toricCuspCap.cuspEnd q) = Center.Native.toricCuspCap.baseEnd q
MISSING: `Center.Native.Complex.CuspFilling.nativeEndOpen`
MISSING: `Center.Native.Complex.CuspFilling.native_attachment_exists`
MISSING: `Center.Native.Complex.CuspFilling.native_filled_comparison_exists`
MISSING: `Center.Native.Complex.CuspFilling.native_regluing`
Center.Native.Complex.CuspFilling.naturalCapAtlas : ComplexGeometry.Atlas (Fin 3 → ℂ) Center.Native.ToricCap.Cap
Center.Native.Complex.Finite.finiteToOpen : (i : Fin 2) →
  (r : Center.Native.FinitePoint.Charts.Radius i) →
    Center.Native.FinitePoint.Charts.Neighborhood 0 i r → Center.Native.OpenCenter
Center.Native.Complex.Finite.finiteToOpen_localBiholomorphic : ∀ (P : Center.Native.Complex.PeriodInput) (i : Fin 2)
  (r : Center.Native.FinitePoint.Charts.Radius i),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3)))
    (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 (Center.Native.Complex.Finite.finiteToOpen i r)
Center.Native.Complex.Finite.finiteToOpen_projection : ∀ (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
  (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r),
  Center.Native.baseProjection (Center.Native.Complex.Finite.finiteToOpen i r q) =
    Center.Native.Complex.Finite.finiteBaseToOpen i r (Center.Native.Complex.Finite.finiteProjection i r q)
Center.Native.Complex.NativeAnnularParameters : ℂ → Type
@Center.Native.Complex.NativeAnnularParameters.R : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeAnnularParameters.inner : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeAnnularParameters.outer : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeBoundaryAnnulus : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → Type
Center.Native.Complex.NativeFanIndex : Type
Center.Native.Complex.NativeFilledNeighborhood : ℝ → Type
Center.Native.Complex.PeriodInput : Type
Center.Native.Complex.PeriodInput.periods : Center.Native.Complex.PeriodInput →
  ComplexGeometry.HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas Center.Native.Complex.realForm
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.Complex.coarseBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.BaseOrbifold
Center.Native.Complex.constructedOpenAtlas : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.constructedOpen_projection : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c),
  ComplexGeometry.Hol (Center.Native.Complex.constructedOpenAtlas c hc).charts
      Center.Native.Complex.coarseBaseAtlas.charts Center.Native.baseProjection ∧
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas (Center.Native.Complex.constructedPeriodInput c hc).periods).charts
      (Center.Native.Complex.constructedOpenAtlas c hc).charts Center.Native.openCenterMk
Center.Native.Complex.constructedPeriodInput : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → Center.Native.Complex.PeriodInput
Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ
@Center.Native.Complex.nativeBoundaryComparison : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    Center.Native.Complex.AdmissibleConstant c →
      Center.Native.Complex.NativeBoundaryAnnulus P ≃ₜ Center.Native.Complex.NativeBoundaryAnnulus P
Center.Native.Complex.nativeBoundaryDelta : ℂ → ℝ → ℝ → ℝ → Center.Native.E 4
@Center.Native.Complex.nativeBoundaryDelta_continuous : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c),
  Center.Native.Complex.AdmissibleConstant c →
    Continuous fun p => Center.Native.Complex.nativeBoundaryDelta c P.R p.1 ↑p.2
@Center.Native.Complex.nativeBoundaryDelta_defect : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (θ : ℝ) (r : ↑(Set.Ioo P.inner P.outer)),
  Center.Native.Complex.nativeBoundaryDelta c P.R (θ + 1) ↑r -
      Center.Native.Complex.nativePeripheralLinear (Center.Native.Complex.nativeBoundaryDelta c P.R θ ↑r) =
    0
@Center.Native.Complex.nativeBoundaryDelta_explicit : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (θ : ℝ) (r : ↑(Set.Ioo P.inner P.outer)),
  Center.Native.Complex.nativeBoundaryDelta c P.R θ ↑r = Center.Native.Complex.nativeExplicitDelta c P.R θ ↑r
Center.Native.Complex.nativeBoundaryMk : ℝ → Center.Native.E 4 → Center.Native.MappingTorus
Center.Native.Complex.nativeCuspCorrection : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
Center.Native.Complex.nativeCuspPeriodData : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → ComplexGeometry.CuspPeriodData 2
Center.Native.Complex.nativeDiscriminantMinimum : ℝ
Center.Native.Complex.nativeFilledNeighborhoodTopology : (ρ : ℝ) →
  TopologicalSpace (Center.Native.Complex.NativeFilledNeighborhood ρ)
Center.Native.Complex.nativeLogPeriodMap : ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ
Center.Native.Complex.nativeRadialBaseChange : ℝ → ℂ → ℂ
Center.Native.Complex.nativeSmoothFan : ComplexGeometry.SmoothFan 3 Center.Native.Complex.NativeFanIndex
Center.Native.Complex.nativeSmoothFan_cones : ∀ (i : Center.Native.Complex.NativeFanIndex),
  (Center.Native.Complex.nativeSmoothFan.cone i).realCone = ↑i
Center.Native.Complex.open_projection_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (Center.Native.Complex.periodOpenAtlas P).charts Center.Native.Complex.coarseBaseAtlas.charts
    Center.Native.baseProjection
Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)
Center.Native.CuspCapData.Cap : Center.Native.CuspCapData → Type
Center.Native.CuspCapData.Glued : Center.Native.CuspCapData → ℤ → Type
Center.Native.CuspCapData.capInclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → D.Cap → D.Glued ℓ
Center.Native.CuspCapData.capProjection : (self : Center.Native.CuspCapData) → self.Cap → Center.Native.CompactBase
Center.Native.CuspCapData.cuspEnd : Center.Native.CuspCapData →
  Center.Native.MappingTorus × ↑Center.Native.Collar → Center.Native.OpenCenter
Center.Native.CuspCapData.inclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → Center.Native.OpenCenter → D.Glued ℓ
Center.Native.CuspCapData.shearedCollar : (D : Center.Native.CuspCapData) →
  ℤ → Center.Native.MappingTorus × ↑Center.Native.Collar → D.Cap
Center.Native.CuspCapData.topologicalSpace : (self : Center.Native.CuspCapData) → TopologicalSpace self.Cap
Center.Native.E : ℕ → Type
@Center.Native.Homeomorph.instMulActionSelf : {X : Type u_1} → [inst : TopologicalSpace X] → MulAction (X ≃ₜ X) X
@Center.Native.LatticeData.DeckGroup : {n : ℕ} →
  Center.Native.LatticeData n → Subgroup (Center.Native.Total n ≃ₜ Center.Native.Total n)
@Center.Native.LatticeData.instMulActionSubtypeHomeomorphTotalMemSubgroupDeckGroup : {n : ℕ} →
  (D : Center.Native.LatticeData n) → MulAction (↥D.DeckGroup) (Center.Native.Total n)
Center.Native.MappingTorus : Type
Center.Native.ModelSpace : Type
Center.Native.M₀ : Center.Native.M4
Center.Native.M₀inv : Center.Native.M4
Center.Native.OpenCenter : Type
Center.Native.Placeholders : Type 1
Center.Native.Placeholders.closed_eq : ∀ (P : Center.Native.Placeholders), P.closed = Center.Native.closedCenter
Center.Native.ToricCap.Cap : Type
Center.Native.ToricCap.Cap.instChartedSpace : ChartedSpace Center.Native.ModelSpace Center.Native.ToricCap.Cap
Center.Native.ToricCap.Deck : Type
Center.Native.ToricCap.Threefold : Type
Center.Native.ToricCap.Tube : Type
Center.Native.ToricCap.capHeight : Center.Native.ToricCap.Cap → ℂ
Center.Native.ToricCap.capHeight_collar_ne_zero : ∀ (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  Center.Native.ToricCap.capHeight (Center.Native.ToricCap.collar q) ≠ 0
Center.Native.ToricCap.collar : Center.Native.MappingTorus × ↑Center.Native.Collar → Center.Native.ToricCap.Cap
Center.Native.ToricCap.collar_image_radial : ∀ (P : ℝ → Prop),
  Center.Native.ToricCap.collar '' {q | P ↑q.2} =
    {p | Center.Native.ToricCap.capHeight p ≠ 0 ∧ P ‖Center.Native.ToricCap.capHeight p‖}
Center.Native.ToricCap.collar_isOpenEmbedding : Topology.IsOpenEmbedding Center.Native.ToricCap.collar
Center.Native.ToricCap.continuous_capHeight : Continuous Center.Native.ToricCap.capHeight
@Center.Native.ToricCap.exists_collar_eq : ∀ {p : Center.Native.ToricCap.Cap},
  Center.Native.ToricCap.capHeight p ≠ 0 → ∃ q, Center.Native.ToricCap.collar q = p
Center.Native.ToricCap.instMulActionDeckTube : MulAction Center.Native.ToricCap.Deck Center.Native.ToricCap.Tube
Center.Native.ToricCap.instTopologicalSpaceThreefold : TopologicalSpace Center.Native.ToricCap.Threefold
Center.Native.ToricCap.norm_capHeight_collar : ∀ (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  ‖Center.Native.ToricCap.capHeight (Center.Native.ToricCap.collar q)‖ = ↑q.2
Center.Native.ToricCap.norm_capHeight_lt_one : ∀ (p : Center.Native.ToricCap.Cap),
  ‖Center.Native.ToricCap.capHeight p‖ < 1
Center.Native.ToricCap.tubeSet : Set Center.Native.ToricCap.Threefold
Center.Native.Torus : ℕ → Type
Center.Native.Total : ℕ → Type
Center.Native.baseMk : UpperHalfPlane → Center.Native.BaseOrbifold
Center.Native.baseProjection : Center.Native.OpenCenter → Center.Native.BaseOrbifold
Center.Native.closedCenter : Center.Native.ClosedCenter
Center.Native.closedCenter_Space : ∀ (ℓ : ℤ), Center.Native.closedCenter.Space ℓ = Center.Native.toricCuspCap.Glued ℓ
Center.Native.closedCenter_homologySix : Nonempty
  (↑(SingularMayerVietoris.SingularHomology (Center.Native.closedCenter.Space 0) 6) ≃ₗ[ℤ] ℤ)
Center.Native.cuspMap : Center.Native.Torus 4 → Center.Native.Torus 4
Center.Native.cuspPoint : Center.Native.CompactBase
Center.Native.cuspShiftTorus : Center.Native.Torus 4
Center.Native.glueAction : Multiplicative ℤ →* Center.Native.Torus 4 × ℝ ≃ₜ Center.Native.Torus 4 × ℝ
Center.Native.instMulActionΓUpperHalfPlane : MulAction Center.Native.Γ UpperHalfPlane
@Center.Native.intAct : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Center.Native.Torus n → Center.Native.Torus n
Center.Native.mathoverflow_1973_of_native : ∀ (P : Center.Native.Placeholders)
  (A : Center.Native.AnalyticRealization P.closed),
  ∃ atlas, IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 ↑(Metric.sphere 0 1)
Center.Native.paperData : Center.Native.LatticeData 4
@Center.Native.realMat : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℝ
Center.Native.toricCuspCap : Center.Native.CuspCapData
Center.Native.toricProjection : (ℓ : ℤ) → Center.Native.ToricClosed ℓ → Center.Native.CompactBase
Center.Native.toric_simplyConnectedSpace_zero : SimplyConnectedSpace (Center.Native.ToricClosed 0)
Center.Native.Γ : Type
ChartedSpace : (H : Type u_1) → [TopologicalSpace H] → (M : Type u_2) → [TopologicalSpace M] → Type (max u_1 u_2)
@ChartedSpace.atlas : {H : Type u_1} →
  {inst : TopologicalSpace H} →
    {M : Type u_2} → {inst_1 : TopologicalSpace M} → [self : ChartedSpace H M] → Set (OpenPartialHomeomorph M H)
@ChartedSpace.chartAt : {H : Type u_1} →
  {inst : TopologicalSpace H} →
    {M : Type u_2} → {inst_1 : TopologicalSpace M} → [self : ChartedSpace H M] → M → OpenPartialHomeomorph M H
CommCStarAlgebra.toNonUnitalCommCStarAlgebra : (A : Type u_1) → [CommCStarAlgebra A] → NonUnitalCommCStarAlgebra A
@CommCStarAlgebra.toNormedCommRing : {A : Type u_1} → [self : CommCStarAlgebra A] → NormedCommRing A
@CommRing.toNonUnitalCommRing : {α : Type u_1} → [s : CommRing α] → NonUnitalCommRing α
@CommRing.toRing : {α : Type u_1} → [self : CommRing α] → Ring α
CompactSpace : (X : Type u_1) → [TopologicalSpace X] → Prop
@compl : {α : Type u_1} → [self : Compl α] → α → α
ℂ : Type
Complex.I : ℂ
Complex.addCommGroup : AddCommGroup ℂ
Complex.exp : ℂ → ℂ
Complex.im : ℂ → ℝ
Complex.instAdd : Add ℂ
Complex.instAddCommMonoid : AddCommMonoid ℂ
Complex.instDecidableEq : DecidableEq ℂ
Complex.instDenselyNormedField : DenselyNormedField ℂ
Complex.instDivInvMonoid : DivInvMonoid ℂ
Complex.instField : Field ℂ
Complex.instIntCast : IntCast ℂ
Complex.instMul : Mul ℂ
Complex.instNatCast : NatCast ℂ
Complex.instNeg : Neg ℂ
Complex.instNonUnitalCommRing : NonUnitalCommRing ℂ
Complex.instNorm : Norm ℂ
Complex.instNormedAddCommGroup : NormedAddCommGroup ℂ
Complex.instNormedField : NormedField ℂ
Complex.instOne : One ℂ
Complex.instRCLike : RCLike ℂ
Complex.instSemiring : Semiring ℂ
Complex.instSub : Sub ℂ
Complex.instZero : Zero ℂ
Complex.ofReal : ℝ → ℂ
Complex.re : ℂ → ℝ
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
ComplexGeometry.CuspFilling.Correction : ℕ → Type
@ComplexGeometry.CuspFilling.CrossingAt : {d : ℕ} →
  {X : Type u_1} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas (Fin d → ℂ) X → (X → ℂ) → X → ℕ → Prop
@ComplexGeometry.CuspFilling.IsotopyOver : {A : Type u_1} →
  [inst : TopologicalSpace A] → {B : Type u_2} → (A → B) → A ≃ₜ A → A ≃ₜ A → Prop
ComplexGeometry.CuspFilling.PeriodicFan : ℕ → Type u_1 → Type u_1
@ComplexGeometry.CuspFilling.PeriodicFan.block : {g : ℕ} →
  {ι : Type u_1} → ComplexGeometry.CuspFilling.PeriodicFan g ι → Matrix (Fin g) (Fin g) ℤ
@ComplexGeometry.CuspFilling.PeriodicFan.fan : {g : ℕ} →
  {ι : Type u_1} → ComplexGeometry.CuspFilling.PeriodicFan g ι → ComplexGeometry.SmoothFan (g + 1) ι
@ComplexGeometry.CuspFilling.extend_end_isotopy : ∀ {A : Type u_1} [inst : TopologicalSpace A] [CompactSpace A]
  {O : Type u_2} [inst_2 : TopologicalSpace O] {B : Type u_3} [TopologicalSpace B] (a : ℝ),
  0 < a →
    ∀ (θ : A → AddCircle 1),
      Continuous θ →
        ∀ (e : A × ↑(ComplexGeometry.CuspFilling.Radius a) → O),
          Topology.IsOpenEmbedding e →
            (∃ d₀, 0 < d₀ ∧ d₀ < a ∧ ∀ (d : ℝ), 0 < d → d ≤ d₀ → IsClosed (e '' {z | ↑z.2 ≤ d})) →
              ∀ (p : O → B) (β : AddCircle 1 × ↑(ComplexGeometry.CuspFilling.Radius a) → B),
                (∀ (z : A × ↑(ComplexGeometry.CuspFilling.Radius a)), p (e z) = β (θ z.1, z.2)) →
                  ∀ (Ψ : ↑(ComplexGeometry.CuspFilling.Radius a) → A ≃ₜ A),
                    (Continuous fun z => (Ψ z.1) z.2) →
                      (Continuous fun z => (Ψ z.1).symm z.2) →
                        (∀ (r : ↑(ComplexGeometry.CuspFilling.Radius a)) (x : A), θ ((Ψ r) x) = θ x) →
                          ∀ (b : ↑(ComplexGeometry.CuspFilling.Radius a)),
                            ComplexGeometry.CuspFilling.IsotopyOver θ (Homeomorph.refl A) (Ψ b) →
                              ∃ b' d,
                                0 < b' ∧
                                  b' ≤ ↑b ∧
                                    b' < d ∧
                                      d < a ∧
                                        ∃ K,
                                          (∀ (x : O), p (K x) = p x) ∧
                                            (∀ (x : A) (r : ↑(ComplexGeometry.CuspFilling.Radius a)),
                                                ↑r ≤ b' → K (e (x, r)) = e ((Ψ r) x, r)) ∧
                                              ∀ x ∉ e '' {z | ↑z.2 < d}, K x = x
@ComplexGeometry.CuspFilling.filling_exists : ∀ {g : ℕ} {ι : Type u_1} [Countable ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
  0 < ε →
    ∃ ρ, ∃ (hρ : ρ ≤ C.radius), 0 < ρ ∧ ρ < C.radius ∧ Nonempty (ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε)
@ComplexGeometry.CuspFilling.punctured_uniformization : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (ε : ℝ) (F : ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε) (a : ℝ)
  (ha : a ∈ Set.Icc (-ε) (1 + ε)),
  let D := ComplexGeometry.CuspFilling.restrictedPeriods P C ρ hρ ε F a ha;
  ∃ e,
    ComplexGeometry.Bihol (ComplexGeometry.cuspLogAtlas D).charts inferInstance e ∧
      ∀ (p : ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin g → ℂ)),
        ↑(e (ComplexGeometry.cuspLogMk D p)) =
            ComplexGeometry.CuspFilling.filledMk P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
              (ComplexGeometry.CuspFilling.denseTorusPoint P ρ (ComplexGeometry.cuspExpPoint D p)) ∧
          ↑(ComplexGeometry.CuspFilling.filledHeight P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
                ↑(e (ComplexGeometry.cuspLogMk D p))) =
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1)
@ComplexGeometry.CuspPeriodData.radius : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℝ
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.HolOn : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
@ComplexGeometry.HolomorphicPeriodFamily.plane : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type u_4} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type u_5} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → B → Submodule ℂ W
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.Smooth : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
ComplexGeometry.SmoothFan : ℕ → Type u_1 → Type u_1
@ComplexGeometry.ToricFanSpace : {n : ℕ} → {ι : Type u_1} → ComplexGeometry.SmoothFan n ι → Type u_1
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.realMatrixOperator : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →L[ℝ] Fin n → ℝ
@ComplexGeometry.toricFanTopology : {n : ℕ} →
  {ι : Type u_1} → (fan : ComplexGeometry.SmoothFan n ι) → TopologicalSpace (ComplexGeometry.ToricFanSpace fan)
@ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type u_3}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace E M] {N : Type u_4} [inst_6 : TopologicalSpace N]
  [inst_7 : ChartedSpace F N] {n : WithTop ℕ∞} {D : Type u_5} [inst_8 : NormedAddCommGroup D] [inst_9 : NormedSpace ℂ D]
  {X : Type u_6} [inst_10 : TopologicalSpace X] [inst_11 : ChartedSpace D X] {φ : M → N} {g : N → X} {x : M},
  IsLocalDiffeomorphAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) n φ x →
    ContMDiffAt (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ D) n (g ∘ φ) x →
      ContMDiffAt (modelWithCornersSelf ℂ F) (modelWithCornersSelf ℂ D) n g (φ x)
@ComplexManifold.coverAtlas : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {ι : Type u_3} → (c : ι → OpenPartialHomeomorph X E) → (∀ (x : X), ∃ i, x ∈ (c i).source) → ChartedSpace E X
@ComplexManifold.coverAtlas_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {X : Type u_2} [inst_2 : TopologicalSpace X] {ι : Type u_3} (c : ι → OpenPartialHomeomorph X E)
  (hcov : ∀ (x : X), ∃ i, x ∈ (c i).source),
  (∀ (i j : ι), ContDiffOn ℂ 1 (↑((c i).symm.trans (c j))) ((c i).symm.trans (c j)).source) →
    IsManifold (modelWithCornersSelf ℂ E) 1 X
@ComplexManifold.coverAtlas_unique : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {X : Type u_2} [inst_2 : TopologicalSpace X] {ι : Type u_3} (c : ι → OpenPartialHomeomorph X E)
  (hcov : ∀ (x : X), ∃ i, x ∈ (c i).source),
  (∀ (i j : ι), ContDiffOn ℂ 1 (↑((c i).symm.trans (c j))) ((c i).symm.trans (c j)).source) →
    ∀ (d : ChartedSpace E X),
      IsManifold (modelWithCornersSelf ℂ E) 1 X →
        (∀ (i : ι), c i ∈ ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) d) →
          ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) (ComplexManifold.coverAtlas c hcov) =
            ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) d
@ComplexManifold.glueAtlas : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {A : Type u_2} →
      [inst_1 : TopologicalSpace A] →
        {X : Type u_3} →
          [inst_2 : TopologicalSpace X] →
            [ChartedSpace E X] →
              {Y : Type u_4} →
                [inst_4 : TopologicalSpace Y] →
                  [ChartedSpace E Y] →
                    {e : A → X} →
                      {f : A → Y} → Topology.IsOpenEmbedding e → Topology.IsOpenEmbedding f → ChartedSpace E (Glue e f)
@ComplexManifold.glueDiffeomorph : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {F : Type u_2} →
        [inst_2 : NormedAddCommGroup F] →
          [inst_3 : NormedSpace ℂ F] →
            {A : Type u_3} →
              [inst_4 : TopologicalSpace A] →
                {X : Type u_4} →
                  [inst_5 : TopologicalSpace X] →
                    [inst_6 : ChartedSpace E X] →
                      {Y : Type u_5} →
                        [inst_7 : TopologicalSpace Y] →
                          [inst_8 : ChartedSpace E Y] →
                            {Z : Type u_6} →
                              [inst_9 : TopologicalSpace Z] →
                                [inst_10 : ChartedSpace F Z] →
                                  {e : A → X} →
                                    {f : A → Y} →
                                      (he : Topology.IsOpenEmbedding e) →
                                        (hf : Topology.IsOpenEmbedding f) →
                                          [IsManifold (modelWithCornersSelf ℂ E) 1 X] →
                                            [IsManifold (modelWithCornersSelf ℂ E) 1 Y] →
                                              [IsManifold (modelWithCornersSelf ℂ F) 1 Z] →
                                                ComplexManifold.overlapHolomorphic he hf →
                                                  (g : X → Z) →
                                                    (h : Y → Z) →
                                                      (hgh : ∀ (a : A), g (e a) = h (f a)) →
                                                        IsLocalDiffeomorph (modelWithCornersSelf ℂ E)
                                                            (modelWithCornersSelf ℂ F) 1 g →
                                                          IsLocalDiffeomorph (modelWithCornersSelf ℂ E)
                                                              (modelWithCornersSelf ℂ F) 1 h →
                                                            Function.Injective g →
                                                              Function.Injective h →
                                                                Set.range g ∪ Set.range h = Set.univ →
                                                                  (∀ (x : X) (y : Y),
                                                                      g x = h y → ∃ a, x = e a ∧ y = f a) →
                                                                    { d // ⇑d = Glue.lift g h hgh }
@ComplexManifold.holomorphic_glue_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {A : Type u_3} [inst_4 : TopologicalSpace A]
  {X : Type u_4} [inst_5 : TopologicalSpace X] [inst_6 : ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) 1 X]
  {Y : Type u_5} [inst_8 : TopologicalSpace Y] [inst_9 : ChartedSpace E Y] [IsManifold (modelWithCornersSelf ℂ E) 1 Y]
  {Z : Type u_6} [inst_11 : TopologicalSpace Z] [inst_12 : ChartedSpace F Z] [IsManifold (modelWithCornersSelf ℂ F) 1 Z]
  {e : A → X} {f : A → Y} (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f),
  ComplexManifold.overlapHolomorphic he hf →
    ∀ (Φ : Glue e f → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ↔
        ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 (Φ ∘ Glue.inl e f) ∧
          ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 (Φ ∘ Glue.inr e f)
@ComplexManifold.holomorphic_glue_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {A : Type u_3} [inst_4 : TopologicalSpace A]
  {X : Type u_4} [inst_5 : TopologicalSpace X] [inst_6 : ChartedSpace E X] [IsManifold (modelWithCornersSelf ℂ E) 1 X]
  {Y : Type u_5} [inst_8 : TopologicalSpace Y] [inst_9 : ChartedSpace E Y] [IsManifold (modelWithCornersSelf ℂ E) 1 Y]
  {Z : Type u_6} [inst_11 : TopologicalSpace Z] [inst_12 : ChartedSpace F Z] [IsManifold (modelWithCornersSelf ℂ F) 1 Z]
  {e : A → X} {f : A → Y} (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f),
  ComplexManifold.overlapHolomorphic he hf →
    ∀ (g : X → Z) (h : Y → Z) (hgh : ∀ (a : A), g (e a) = h (f a)),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 g →
        ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 h →
          ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 (Glue.lift g h hgh)
@ComplexManifold.maxAtlas : {H : Type u_1} →
  [inst : TopologicalSpace H] →
    {M : Type u_2} →
      [inst_1 : TopologicalSpace M] → StructureGroupoid H → ChartedSpace H M → Set (OpenPartialHomeomorph M H)
@ComplexManifold.openEmbeddingCoverAtlas : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {ι : Type u_3} →
          {P : ι → Type u_4} →
            [inst_2 : (i : ι) → TopologicalSpace (P i)] →
              [(i : ι) → ChartedSpace E (P i)] →
                (e : (i : ι) → P i → X) →
                  (∀ (i : ι), Topology.IsOpenEmbedding (e i)) → (∀ (x : X), ∃ i p, e i p = x) → ChartedSpace E X
@ComplexManifold.openEmbeddingCover_isManifold : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {X : Type u_2} [inst_2 : TopologicalSpace X] {ι : Type u_3} {P : ι → Type u_4}
  [inst_3 : (i : ι) → TopologicalSpace (P i)] [inst_4 : (i : ι) → ChartedSpace E (P i)] (e : (i : ι) → P i → X)
  (he : ∀ (i : ι), Topology.IsOpenEmbedding (e i)) (hcov : ∀ (x : X), ∃ i p, e i p = x)
  [∀ (i : ι), IsManifold (modelWithCornersSelf ℂ E) 1 (P i)],
  (∀ (p q : Sigma P),
      have φ := (chartAt E p.snd).lift_openEmbedding ⋯;
      have ψ := (chartAt E q.snd).lift_openEmbedding ⋯;
      ContDiffOn ℂ 1 (↑(φ.symm.trans ψ)) (φ.symm.trans ψ).source) →
    IsManifold (modelWithCornersSelf ℂ E) 1 X ∧
      ∀ (i : ι), IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 (e i)
ConnectedSpace : (α : Type u_1) → [TopologicalSpace α] → Prop
ContDiffOn : (𝕜 : Type u_1) →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [NormedSpace 𝕜 E] →
          {F : Type u_3} → [inst_3 : NormedAddCommGroup F] → [NormedSpace 𝕜 F] → WithTop ℕ∞ → (E → F) → Set E → Prop
@ContMDiff : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              ModelWithCorners 𝕜 E H →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [ChartedSpace H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup E'] →
                          [inst_7 : NormedSpace 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace H'] →
                                ModelWithCorners 𝕜 E' H' →
                                  {M' : Type u_7} →
                                    [inst : TopologicalSpace M'] → [ChartedSpace H' M'] → WithTop ℕ∞ → (M → M') → Prop
@ContMDiffOn : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              ModelWithCorners 𝕜 E H →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [ChartedSpace H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup E'] →
                          [inst_7 : NormedSpace 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace H'] →
                                ModelWithCorners 𝕜 E' H' →
                                  {M' : Type u_7} →
                                    [inst : TopologicalSpace M'] →
                                      [ChartedSpace H' M'] → WithTop ℕ∞ → (M → M') → Set M → Prop
@Continuous : {X : Type u_1} → {Y : Type u_2} → [TopologicalSpace X] → [TopologicalSpace Y] → (X → Y) → Prop
ContinuousAddEquiv : (G : Type u_1) →
  [TopologicalSpace G] → (H : Type u_2) → [TopologicalSpace H] → [Add G] → [Add H] → Type (max u_1 u_2)
@ContinuousAddEquiv.instEquivLike : {M : Type u_1} →
  {N : Type u_2} →
    [inst : TopologicalSpace M] →
      [inst_1 : TopologicalSpace N] → [inst_2 : Add M] → [inst_3 : Add N] → EquivLike (M ≃ₜ+ N) M N
@ContinuousAt : {X : Type u_1} → {Y : Type u_2} → [TopologicalSpace X] → [TopologicalSpace Y] → (X → Y) → X → Prop
@ContinuousLinearEquiv : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        (σ : R →+* S) →
          {σ' : S →+* R} →
            [RingHomInvPair σ σ'] →
              [RingHomInvPair σ' σ] →
                (M : Type u_3) →
                  [TopologicalSpace M] →
                    [inst_5 : AddCommMonoid M] →
                      (M₂ : Type u_4) →
                        [TopologicalSpace M₂] →
                          [inst_7 : AddCommMonoid M₂] → [Module R M] → [Module S M₂] → Type (max u_3 u_4)
@ContinuousLinearEquiv.equivLike : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {σ₂₁ : R₂ →+* R₁} →
            [inst_2 : RingHomInvPair σ₁₂ σ₂₁] →
              [inst_3 : RingHomInvPair σ₂₁ σ₁₂] →
                {M₁ : Type u_3} →
                  [inst_4 : TopologicalSpace M₁] →
                    [inst_5 : AddCommMonoid M₁] →
                      {M₂ : Type u_4} →
                        [inst_6 : TopologicalSpace M₂] →
                          [inst_7 : AddCommMonoid M₂] →
                            [inst_8 : Module R₁ M₁] → [inst_9 : Module R₂ M₂] → EquivLike (M₁ ≃SL[σ₁₂] M₂) M₁ M₂
@ContinuousLinearEquiv.symm : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {σ₂₁ : R₂ →+* R₁} →
            [inst_2 : RingHomInvPair σ₁₂ σ₂₁] →
              [inst_3 : RingHomInvPair σ₂₁ σ₁₂] →
                {M₁ : Type u_3} →
                  [inst_4 : TopologicalSpace M₁] →
                    [inst_5 : AddCommMonoid M₁] →
                      {M₂ : Type u_4} →
                        [inst_6 : TopologicalSpace M₂] →
                          [inst_7 : AddCommMonoid M₂] →
                            [inst_8 : Module R₁ M₁] → [inst_9 : Module R₂ M₂] → (M₁ ≃SL[σ₁₂] M₂) → M₂ ≃SL[σ₂₁] M₁
@ContinuousLinearEquiv.toContinuousLinearMap : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {σ₂₁ : R₂ →+* R₁} →
            [inst_2 : RingHomInvPair σ₁₂ σ₂₁] →
              [inst_3 : RingHomInvPair σ₂₁ σ₁₂] →
                {M₁ : Type u_3} →
                  [inst_4 : TopologicalSpace M₁] →
                    [inst_5 : AddCommMonoid M₁] →
                      {M₂ : Type u_4} →
                        [inst_6 : TopologicalSpace M₂] →
                          [inst_7 : AddCommMonoid M₂] →
                            [inst_8 : Module R₁ M₁] → [inst_9 : Module R₂ M₂] → (M₁ ≃SL[σ₁₂] M₂) → M₁ →SL[σ₁₂] M₂
@ContinuousLinearEquiv.toHomeomorph : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {σ₂₁ : R₂ →+* R₁} →
            [inst_2 : RingHomInvPair σ₁₂ σ₂₁] →
              [inst_3 : RingHomInvPair σ₂₁ σ₁₂] →
                {M₁ : Type u_3} →
                  [inst_4 : TopologicalSpace M₁] →
                    [inst_5 : AddCommMonoid M₁] →
                      {M₂ : Type u_4} →
                        [inst_6 : TopologicalSpace M₂] →
                          [inst_7 : AddCommMonoid M₂] →
                            [inst_8 : Module R₁ M₁] → [inst_9 : Module R₂ M₂] → (M₁ ≃SL[σ₁₂] M₂) → M₁ ≃ₜ M₂
@ContinuousLinearMap : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        (R →+* S) →
          (M : Type u_3) →
            [TopologicalSpace M] →
              [inst_3 : AddCommMonoid M] →
                (M₂ : Type u_4) →
                  [TopologicalSpace M₂] →
                    [inst_5 : AddCommMonoid M₂] → [Module R M] → [Module S M₂] → Type (max u_3 u_4)
@ContinuousLinearMap.funLike : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {M₁ : Type u_3} →
            [inst_2 : TopologicalSpace M₁] →
              [inst_3 : AddCommMonoid M₁] →
                {M₂ : Type u_4} →
                  [inst_4 : TopologicalSpace M₂] →
                    [inst_5 : AddCommMonoid M₂] →
                      [inst_6 : Module R₁ M₁] → [inst_7 : Module R₂ M₂] → FunLike (M₁ →SL[σ₁₂] M₂) M₁ M₂
@ContinuousLinearMap.hasOpNorm : {𝕜 : Type u_1} →
  {𝕜₂ : Type u_2} →
    {E : Type u_3} →
      {F : Type u_4} →
        [inst : SeminormedAddCommGroup E] →
          [inst_1 : SeminormedAddCommGroup F] →
            [inst_2 : NontriviallyNormedField 𝕜] →
              [inst_3 : NontriviallyNormedField 𝕜₂] →
                [inst_4 : NormedSpace 𝕜 E] → [inst_5 : NormedSpace 𝕜₂ F] → {σ₁₂ : 𝕜 →+* 𝕜₂} → Norm (E →SL[σ₁₂] F)
@ContinuousLinearMap.toLinearMap : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        {σ : R →+* S} →
          {M : Type u_3} →
            [inst_2 : TopologicalSpace M] →
              [inst_3 : AddCommMonoid M] →
                {M₂ : Type u_4} →
                  [inst_4 : TopologicalSpace M₂] →
                    [inst_5 : AddCommMonoid M₂] →
                      [inst_6 : Module R M] → [inst_7 : Module S M₂] → (M →SL[σ] M₂) → M →ₛₗ[σ] M₂
@ContinuousLinearMap.topologicalSpace : {𝕜₁ : Type u_1} →
  {𝕜₂ : Type u_2} →
    [inst : NormedField 𝕜₁] →
      [inst_1 : NormedField 𝕜₂] →
        {σ : 𝕜₁ →+* 𝕜₂} →
          {E : Type u_3} →
            {F : Type u_4} →
              [inst_2 : AddCommGroup E] →
                [inst_3 : Module 𝕜₁ E] →
                  [inst_4 : AddCommGroup F] →
                    [inst_5 : Module 𝕜₂ F] →
                      [inst_6 : TopologicalSpace E] →
                        [inst_7 : TopologicalSpace F] → [IsTopologicalAddGroup F] → TopologicalSpace (E →SL[σ] F)
@ContinuousLinearMap.zero : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    [inst : Semiring R₁] →
      [inst_1 : Semiring R₂] →
        {σ₁₂ : R₁ →+* R₂} →
          {M₁ : Type u_3} →
            [inst_2 : TopologicalSpace M₁] →
              [inst_3 : AddCommMonoid M₁] →
                {M₂ : Type u_4} →
                  [inst_4 : TopologicalSpace M₂] →
                    [inst_5 : AddCommMonoid M₂] →
                      [inst_6 : Module R₁ M₁] → [inst_7 : Module R₂ M₂] → Zero (M₁ →SL[σ₁₂] M₂)
ContinuousMap : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace X] → [TopologicalSpace Y] → Type (max u_1 u_2)
@ContinuousMap.instFunLike : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → FunLike C(X, Y) X Y
ContinuousSMul : (M : Type u_1) → (X : Type u_2) → [SMul M X] → [TopologicalSpace M] → [TopologicalSpace X] → Prop
@DFunLike.coe : {F : Sort u_1} →
  {α : outParam (Sort u_2)} → {β : outParam (α → Sort u_3)} → [self : DFunLike F α β] → F → (a : α) → β a
@DenselyNormedField.toNontriviallyNormedField : {α : Type u_1} → [DenselyNormedField α] → NontriviallyNormedField α
@Diffeomorph : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {E' : Type u_3} →
            [inst_3 : NormedAddCommGroup E'] →
              [inst_4 : NormedSpace 𝕜 E'] →
                {H : Type u_4} →
                  [inst_5 : TopologicalSpace H] →
                    {H' : Type u_5} →
                      [inst_6 : TopologicalSpace H'] →
                        ModelWithCorners 𝕜 E H →
                          ModelWithCorners 𝕜 E' H' →
                            (M : Type u_6) →
                              [inst : TopologicalSpace M] →
                                [ChartedSpace H M] →
                                  (M' : Type u_7) →
                                    [inst : TopologicalSpace M'] →
                                      [ChartedSpace H' M'] → WithTop ℕ∞ → Type (max u_7 u_6)
@Diffeomorph.instEquivLike : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {E' : Type u_3} →
            [inst_3 : NormedAddCommGroup E'] →
              [inst_4 : NormedSpace 𝕜 E'] →
                {H : Type u_4} →
                  [inst_5 : TopologicalSpace H] →
                    {H' : Type u_5} →
                      [inst_6 : TopologicalSpace H'] →
                        {I : ModelWithCorners 𝕜 E H} →
                          {I' : ModelWithCorners 𝕜 E' H'} →
                            {M : Type u_6} →
                              [inst_7 : TopologicalSpace M] →
                                [inst_8 : ChartedSpace H M] →
                                  {M' : Type u_7} →
                                    [inst_9 : TopologicalSpace M'] →
                                      [inst_10 : ChartedSpace H' M'] →
                                        {n : WithTop ℕ∞} → EquivLike (Diffeomorph I I' M M' n) M M'
@Diffeomorph.symm : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {F : Type u_3} →
            [inst_3 : NormedAddCommGroup F] →
              [inst_4 : NormedSpace 𝕜 F] →
                {H : Type u_4} →
                  [inst_5 : TopologicalSpace H] →
                    {G : Type u_5} →
                      [inst_6 : TopologicalSpace G] →
                        {I : ModelWithCorners 𝕜 E H} →
                          {J : ModelWithCorners 𝕜 F G} →
                            {M : Type u_6} →
                              [inst_7 : TopologicalSpace M] →
                                [inst_8 : ChartedSpace H M] →
                                  {N : Type u_7} →
                                    [inst_9 : TopologicalSpace N] →
                                      [inst_10 : ChartedSpace G N] →
                                        {n : WithTop ℕ∞} → Diffeomorph I J M N n → Diffeomorph J I N M n
@Diffeomorph.toHomeomorph : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {F : Type u_3} →
            [inst_3 : NormedAddCommGroup F] →
              [inst_4 : NormedSpace 𝕜 F] →
                {H : Type u_4} →
                  [inst_5 : TopologicalSpace H] →
                    {G : Type u_5} →
                      [inst_6 : TopologicalSpace G] →
                        {I : ModelWithCorners 𝕜 E H} →
                          {J : ModelWithCorners 𝕜 F G} →
                            {M : Type u_6} →
                              [inst_7 : TopologicalSpace M] →
                                [inst_8 : ChartedSpace H M] →
                                  {N : Type u_7} →
                                    [inst_9 : TopologicalSpace N] →
                                      [inst_10 : ChartedSpace G N] → {n : WithTop ℕ∞} → Diffeomorph I J M N n → M ≃ₜ N
DifferentiableOn : (𝕜 : Type u_1) →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : AddCommGroup E] →
        [Module 𝕜 E] →
          [TopologicalSpace E] →
            {F : Type u_3} → [inst_4 : AddCommGroup F] → [Module 𝕜 F] → [TopologicalSpace F] → (E → F) → Set E → Prop
@DistribMulAction.toDistribSMul : {M : Type u_1} →
  {A : Type u_2} → [inst : Monoid M] → [inst_1 : AddMonoid A] → [DistribMulAction M A] → DistribSMul M A
@DistribSMul.toSMulZeroClass : {M : Type u_1} →
  {A : Type u_2} → {inst : AddZeroClass A} → [self : DistribSMul M A] → SMulZeroClass M A
@DivInvMonoid.toDiv : {G : Type u_1} → [self : DivInvMonoid G] → Div G
@DivInvMonoid.toZPow : {G : Type u_1} → [self : DivInvMonoid G] → ZPow G
@DivisionSemiring.toSemiring : {K : Type u_1} → [self : DivisionSemiring K] → Semiring K
ENNReal : Type
ENNReal.instAddCommMonoidWithOne : AddCommMonoidWithOne ENNReal
ℕ∞ : Type
@Eq : {α : Sort u_1} → α → α → Prop
@EquivLike.toFunLike : {E : Sort u_1} → {α : Sort u_2} → {β : Sort u_3} → [EquivLike E α β] → FunLike E α β
EuclideanSpace : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Exists : {α : Sort u_1} → (α → Prop) → Prop
@ExistsUnique : {α : Sort u_1} → (α → Prop) → Prop
@Field.toDivisionRing : {K : Type u_1} → [self : Field K] → DivisionRing K
@Field.toSemifield : {K : Type u_1} → [Field K] → Semifield K
@Filter.EventuallyEq : {α : Type u_1} → {β : Type u_2} → Filter α → (α → β) → (α → β) → Prop
Fin : ℕ → Type
Fin.fintype : (n : ℕ) → Fintype (Fin n)
@Fin.instOfNat : {n : ℕ} → [NeZero n] → {i : ℕ} → OfNat (Fin n) i
FiniteDimensional : (K : Type u_1) →
  (V : Type u_2) → [inst : DivisionRing K] → [inst_1 : AddCommGroup V] → [Module K V] → Prop
@Function.Bijective : {α : Sort u_1} → {β : Sort u_2} → (α → β) → Prop
@Function.Injective : {α : Sort u_1} → {β : Sort u_2} → (α → β) → Prop
@Function.Surjective : {α : Sort u_1} → {β : Sort u_2} → (α → β) → Prop
@Function.comp : {α : Sort u_1} → {β : Sort u_2} → {δ : Sort u_3} → (β → δ) → (α → β) → α → δ
@Function.hasSMul : {ι : Type u_1} → {M : Type u_2} → {α : Type u_3} → [SMul M α] → SMul M (ι → α)
@Glue : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (A → X) → (A → Y) → Type (max u_3 u_2)
@Glue.Separated : {A : Type u_1} →
  {X : Type u_2} → {Y : Type u_3} → [TopologicalSpace X] → [TopologicalSpace Y] → (A → X) → (A → Y) → Prop
@Glue.inl : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (e : A → X) → (f : A → Y) → X → Glue e f
@Glue.inr : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (e : A → X) → (f : A → Y) → Y → Glue e f
@Glue.instTopologicalSpace : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      (e : A → X) → (f : A → Y) → [TopologicalSpace X] → [TopologicalSpace Y] → TopologicalSpace (Glue e f)
@Group.toDivInvMonoid : {G : Type u_1} → [self : Group G] → DivInvMonoid G
@HAdd.hAdd : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HAdd α β γ] → α → β → γ
@HDiv.hDiv : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HDiv α β γ] → α → β → γ
@HMul.hMul : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HMul α β γ] → α → β → γ
@HPow.hPow : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HPow α β γ] → α → β → γ
@HSMul.hSMul : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HSMul α β γ] → α → β → γ
@HSub.hSub : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HSub α β γ] → α → β → γ
@HasFDerivAt : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module 𝕜 E] →
          [inst_3 : TopologicalSpace E] →
            {F : Type u_3} →
              [inst_4 : AddCommGroup F] →
                [inst_5 : Module 𝕜 F] → [inst_6 : TopologicalSpace F] → (E → F) → (E →L[𝕜] F) → E → Prop
Homeomorph : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace X] → [TopologicalSpace Y] → Type (max u_1 u_2)
@Homeomorph.continuous : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  (h : X ≃ₜ Y), Continuous ⇑h
@Homeomorph.instEquivLike : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → EquivLike (X ≃ₜ Y) X Y
@Homeomorph.instGroup : {X : Type u_1} → [inst : TopologicalSpace X] → Group (X ≃ₜ X)
Homeomorph.refl : (X : Type u_1) → [inst : TopologicalSpace X] → X ≃ₜ X
@Homeomorph.subtype : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        {p : X → Prop} → {q : Y → Prop} → (h : X ≃ₜ Y) → (∀ (x : X), p x ↔ q (h x)) → { x // p x } ≃ₜ { y // q y }
@Homeomorph.symm : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → X ≃ₜ Y → Y ≃ₜ X
@Homeomorph.toOpenPartialHomeomorph : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → X ≃ₜ Y → OpenPartialHomeomorph X Y
@Homeomorph.trans : {X : Type u_1} →
  {Y : Type u_2} →
    {Z : Type u_3} →
      [inst : TopologicalSpace X] →
        [inst_1 : TopologicalSpace Y] → [inst_2 : TopologicalSpace Z] → X ≃ₜ Y → Y ≃ₜ Z → X ≃ₜ Z
Iff : Prop → Prop → Prop
@Iff.rfl : ∀ {a : Prop}, a ↔ a
@InnerProductSpace.toNormedSpace : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {inst : RCLike 𝕜} → {inst_1 : SeminormedAddCommGroup E} → [self : InnerProductSpace 𝕜 E] → NormedSpace 𝕜 E
ℤ : Type
@Int.cast : {R : Type u_1} → [IntCast R] → ℤ → R
Int.instAddGroup : AddGroup ℤ
Int.instCommRing : CommRing ℤ
Int.instNegInt : Neg ℤ
@Inv.inv : {α : Type u_1} → [self : Inv α] → α → α
@IsClosed : {X : Type u_1} → [TopologicalSpace X] → Set X → Prop
@IsLocalDiffeomorph : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {F : Type u_3} →
            [inst_3 : NormedAddCommGroup F] →
              [inst_4 : NormedSpace 𝕜 F] →
                {H₁ : Type u_4} →
                  [inst_5 : TopologicalSpace H₁] →
                    {H₂ : Type u_5} →
                      [inst_6 : TopologicalSpace H₂] →
                        ModelWithCorners 𝕜 E H₁ →
                          ModelWithCorners 𝕜 F H₂ →
                            {M : Type u_6} →
                              [inst : TopologicalSpace M] →
                                [ChartedSpace H₁ M] →
                                  {N : Type u_7} →
                                    [inst : TopologicalSpace N] → [ChartedSpace H₂ N] → WithTop ℕ∞ → (M → N) → Prop
@IsLocalDiffeomorphAt : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {F : Type u_3} →
            [inst_3 : NormedAddCommGroup F] →
              [inst_4 : NormedSpace 𝕜 F] →
                {H₁ : Type u_4} →
                  [inst_5 : TopologicalSpace H₁] →
                    {H₂ : Type u_5} →
                      [inst_6 : TopologicalSpace H₂] →
                        ModelWithCorners 𝕜 E H₁ →
                          ModelWithCorners 𝕜 F H₂ →
                            {M : Type u_6} →
                              [inst : TopologicalSpace M] →
                                [ChartedSpace H₁ M] →
                                  {N : Type u_7} →
                                    [inst : TopologicalSpace N] → [ChartedSpace H₂ N] → WithTop ℕ∞ → (M → N) → M → Prop
@IsManifold : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              ModelWithCorners 𝕜 E H →
                WithTop ℕ∞ → (M : Type u_4) → [inst : TopologicalSpace M] → [ChartedSpace H M] → Prop
@IsOpen : {X : Type u_1} → [TopologicalSpace X] → Set X → Prop
@IsOpen.isOpenEmbedding_subtypeVal : ∀ {X : Type u_1} [inst : TopologicalSpace X] {s : Set X},
  IsOpen s → Topology.IsOpenEmbedding Subtype.val
@IsOpen.preimage : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  {f : X → Y}, Continuous f → ∀ {t : Set Y}, IsOpen t → IsOpen (f ⁻¹' t)
@IsOpenQuotientMap : {X : Type u_1} → {Y : Type u_2} → [TopologicalSpace X] → [TopologicalSpace Y] → (X → Y) → Prop
@IsOpenQuotientMap.continuous_comp_iff : ∀ {X : Type u_1} {Y : Type u_2} {Z : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z] {f : X → Y},
  IsOpenQuotientMap f → ∀ {g : Y → Z}, Continuous (g ∘ f) ↔ Continuous g
@IsOpenQuotientMap.prodMap : ∀ {X : Type u_1} {Y : Type u_2} {W : Type u_3} {Z : Type u_4} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z] [inst_3 : TopologicalSpace W] {f : X → Y} {g : Z → W},
  IsOpenQuotientMap f → IsOpenQuotientMap g → IsOpenQuotientMap (Prod.map f g)
IsScalarTower : (M : Type u_1) → (N : Type u_2) → (α : Type u_3) → [SMul M N] → [SMul N α] → [SMul M α] → Prop
IsTopologicalAddGroup : (G : Type u_1) → [TopologicalSpace G] → [AddGroup G] → Prop
@LE.le : {α : Type u_1} → [self : LE α] → α → α → Prop
@LT.lt : {α : Type u_1} → [self : LT α] → α → α → Prop
Lean.Name : Type
Lean.Name.anonymous : Lean.Name
Lean.Name.num : Lean.Name → ℕ → Lean.Name
Lean.Name.str : Lean.Name → String → Lean.Name
@LinearMap : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        (R →+* S) →
          (M : Type u_3) →
            (M₂ : Type u_4) →
              [inst_2 : AddCommMonoid M] →
                [inst_3 : AddCommMonoid M₂] → [Module R M] → [Module S M₂] → Type (max u_3 u_4)
@LinearMap.comp : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    {R₃ : Type u_3} →
      {M₁ : Type u_4} →
        {M₂ : Type u_5} →
          {M₃ : Type u_6} →
            [inst : Semiring R₁] →
              [inst_1 : Semiring R₂] →
                [inst_2 : Semiring R₃] →
                  [inst_3 : AddCommMonoid M₁] →
                    [inst_4 : AddCommMonoid M₂] →
                      [inst_5 : AddCommMonoid M₃] →
                        {module_M₁ : Module R₁ M₁} →
                          {module_M₂ : Module R₂ M₂} →
                            {module_M₃ : Module R₃ M₃} →
                              {σ₁₂ : R₁ →+* R₂} →
                                {σ₂₃ : R₂ →+* R₃} →
                                  {σ₁₃ : R₁ →+* R₃} →
                                    [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] →
                                      (M₂ →ₛₗ[σ₂₃] M₃) → (M₁ →ₛₗ[σ₁₂] M₂) → M₁ →ₛₗ[σ₁₃] M₃
@LinearMap.instFunLike : {R : Type u_1} →
  {S : Type u_2} →
    {M : Type u_3} →
      {M₃ : Type u_4} →
        [inst : Semiring R] →
          [inst_1 : Semiring S] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₃] →
                [inst_4 : Module R M] → [inst_5 : Module S M₃] → {σ : R →+* S} → FunLike (M →ₛₗ[σ] M₃) M M₃
@LinearMap.instZero : {R₁ : Type u_1} →
  {R₂ : Type u_2} →
    {M : Type u_3} →
      {M₂ : Type u_4} →
        [inst : Semiring R₁] →
          [inst_1 : Semiring R₂] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₂] →
                [inst_4 : Module R₁ M] → [inst_5 : Module R₂ M₂] → {σ₁₂ : R₁ →+* R₂} → Zero (M →ₛₗ[σ₁₂] M₂)
@LinearMap.ker : {R : Type u_1} →
  {R₂ : Type u_2} →
    {M : Type u_3} →
      {M₂ : Type u_4} →
        [inst : Semiring R] →
          [inst_1 : Semiring R₂] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₂] →
                [inst_4 : Module R M] → [inst_5 : Module R₂ M₂] → {τ₁₂ : R →+* R₂} → (M →ₛₗ[τ₁₂] M₂) → Submodule R M
@LinearMap.range : {R : Type u_1} →
  {R₂ : Type u_2} →
    {M : Type u_3} →
      {M₂ : Type u_4} →
        [inst : Semiring R] →
          [inst_1 : Semiring R₂] →
            [inst_2 : AddCommMonoid M] →
              [inst_3 : AddCommMonoid M₂] →
                [inst_4 : Module R M] →
                  [inst_5 : Module R₂ M₂] →
                    {τ₁₂ : R →+* R₂} → [RingHomSurjective τ₁₂] → (M →ₛₗ[τ₁₂] M₂) → Submodule R₂ M₂
@MDifferentiableAt : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              ModelWithCorners 𝕜 E H →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [ChartedSpace H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup E'] →
                          [inst_7 : NormedSpace 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace H'] →
                                ModelWithCorners 𝕜 E' H' →
                                  {M' : Type u_7} →
                                    [inst : TopologicalSpace M'] → [ChartedSpace H' M'] → (M → M') → M → Prop
@ManifoldAtlasTransport.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {N : Type u_3} →
      [inst : TopologicalSpace H] →
        [Nonempty H] →
          [inst_2 : TopologicalSpace M] → [inst_3 : TopologicalSpace N] → [ChartedSpace H M] → M ≃ₜ N → ChartedSpace H N
MappingTorus.Circle : Type
@MappingTorus.Torus : {X : Type u_1} → [inst : TopologicalSpace X] → X ≃ₜ X → Type u_1
@MappingTorus.base : {X : Type u_1} →
  [inst : TopologicalSpace X] → (f : X ≃ₜ X) → C(MappingTorus.Torus f, MappingTorus.Circle)
@MappingTorus.base_mk : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X) (p : ℝ × X),
  (MappingTorus.base f) (MappingTorus.mk f p) = ↑p.1
@MappingTorus.deck : {X : Type u_1} → [inst : TopologicalSpace X] → X ≃ₜ X → ℤ → ℝ × X → ℝ × X
@MappingTorus.instLocal1 : {X : Type u_1} →
  [inst : TopologicalSpace X] → (f : X ≃ₜ X) → TopologicalSpace (MappingTorus.Torus f)
@MappingTorus.mk : {X : Type u_1} → [inst : TopologicalSpace X] → (f : X ≃ₜ X) → ℝ × X → MappingTorus.Torus f
@MappingTorus.mk_continuous : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X), Continuous (MappingTorus.mk f)
@MappingTorus.mk_eq_mk_iff : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X) (p q : ℝ × X),
  MappingTorus.mk f p = MappingTorus.mk f q ↔ ∃ n, q.1 = p.1 + ↑n ∧ q.2 = (f ^ (-n)) p.2
@MappingTorus.mk_open : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X), IsOpenMap (MappingTorus.mk f)
@MappingTorus.mk_surjective : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X),
  Function.Surjective (MappingTorus.mk f)
Matrix : Type u_1 → Type u_2 → Type u_3 → Type (max u_1 u_2 u_3)
@Matrix.add : {m : Type u_2} → {n : Type u_3} → {α : Type u_1} → [Add α] → Add (Matrix m n α)
@Matrix.map : {m : Type u_3} → {n : Type u_4} → {α : Type u_1} → {β : Type u_2} → Matrix m n α → (α → β) → Matrix m n β
@Matrix.mulVec : {m : Type u_2} →
  {n : Type u_3} → {α : Type u_1} → [NonUnitalNonAssocSemiring α] → [Fintype n] → Matrix m n α → (n → α) → m → α
@Matrix.neg : {m : Type u_2} → {n : Type u_3} → {α : Type u_1} → [Neg α] → Neg (Matrix m n α)
@Matrix.smul : {m : Type u_2} → {n : Type u_3} → {R : Type u_4} → {α : Type u_1} → [SMul R α] → SMul R (Matrix m n α)
@Matrix.vecCons : {α : Type u_1} → {n : ℕ} → α → (Fin n → α) → Fin n.succ → α
@Matrix.vecEmpty : {α : Type u_1} → Fin 0 → α
@Membership.mem : {α : outParam (Type u_1)} → {γ : Type u_2} → [self : Membership α γ] → γ → α → Prop
@Metric.ball : {α : Type u_1} → [PseudoMetricSpace α] → α → ℝ → Set α
@Metric.sphere : {α : Type u_1} → [PseudoMetricSpace α] → α → ℝ → Set α
@min : {α : Type u_1} → [self : Min α] → α → α → α
Module : (R : Type u_1) → (M : Type u_2) → [Semiring R] → [AddCommMonoid M] → Type (max u_1 u_2)
Module.finrank : (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [Module R M] → ℕ
@Module.toDistribMulAction : {R : Type u_1} →
  {M : Type u_2} → {inst : Semiring R} → {inst_1 : AddCommMonoid M} → [self : Module R M] → DistribMulAction R M
@Monoid.Coprod.instGroup : {G : Type u_1} →
  {H : Type u_2} → [inst : Group G] → [inst_1 : Group H] → Group (Monoid.Coprod G H)
@MonoidHom.range : {G : Type u_1} → [inst : Group G] → {N : Type u_2} → [inst_1 : Group N] → (G →* N) → Subgroup N
@MulAction.instMulAction : {G : Type u_1} →
  {α : Type u_2} → [inst : Group G] → [MulAction G α] → (H : Subgroup G) → MulAction (↥H) α
MulAction.orbitRel : (G : Type u_1) → (α : Type u_2) → [inst : Group G] → [MulAction G α] → Setoid α
Multiplicative : Type u_1 → Type u_1
@Multiplicative.group : {α : Type u_1} → [AddGroup α] → Group (Multiplicative α)
ℕ : Type
Nat.instAtLeastTwoHAddOfNat : ∀ (n : ℕ) [NeZero n], (n + 1).AtLeastTwo
@Nat.instNeZeroSucc : ∀ {n : ℕ}, NeZero (n + 1)
Nat.succ : ℕ → ℕ
@Ne : {α : Sort u_1} → α → α → Prop
@Neg.neg : {α : Type u_1} → [self : Neg α] → α → α
@NegZeroClass.toNeg : {G : Type u_1} → [self : NegZeroClass G] → Neg G
@NegZeroClass.toZero : {G : Type u_1} → [self : NegZeroClass G] → Zero G
@NonUnitalCStarAlgebra.toNormedSpace : {A : Type u_1} → [self : NonUnitalCStarAlgebra A] → NormedSpace ℂ A
@NonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra : {A : Type u_1} →
  [self : NonUnitalCommCStarAlgebra A] → NonUnitalCStarAlgebra A
@NonUnitalCommRing.toNonUnitalNonAssocCommRing : {α : Type u_1} →
  [self : NonUnitalCommRing α] → NonUnitalNonAssocCommRing α
@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing : {α : Type u_1} →
  [self : NonUnitalNonAssocCommRing α] → NonUnitalNonAssocRing α
@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring : {α : Type u_1} →
  [self : NonUnitalNonAssocRing α] → NonUnitalNonAssocSemiring α
@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing : {α : Type u_1} →
  [self : NonUnitalSeminormedCommRing α] → NonUnitalSeminormedRing α
@NonUnitalSeminormedRing.toSeminormedAddCommGroup : {α : Type u_1} →
  [NonUnitalSeminormedRing α] → SeminormedAddCommGroup α
Nonempty : Sort u_1 → Prop
@NontriviallyNormedField.toNormedField : {α : Type u_1} → [self : NontriviallyNormedField α] → NormedField α
@norm : {E : Type u_1} → [self : Norm E] → E → ℝ
NormedAddCommGroup : Type u_1 → Type u_1
@NormedAddCommGroup.toAddCommGroup : {E : Type u_1} → [self : NormedAddCommGroup E] → AddCommGroup E
@NormedAddCommGroup.toNorm : {E : Type u_1} → [self : NormedAddCommGroup E] → Norm E
@NormedAddCommGroup.toSeminormedAddCommGroup : {E : Type u_1} → [NormedAddCommGroup E] → SeminormedAddCommGroup E
@NormedAddTorsor.toAddTorsor : {V : outParam (Type u_1)} →
  {P : Type u_2} →
    {inst : SeminormedAddCommGroup V} → {inst_1 : PseudoMetricSpace P} → [self : NormedAddTorsor V P] → AddTorsor V P
@NormedAlgebra.toAlgebra : {𝕜 : Type u_1} →
  {𝕜' : Type u_2} → {inst : NormedField 𝕜} → {inst_1 : SeminormedRing 𝕜'} → [self : NormedAlgebra 𝕜 𝕜'] → Algebra 𝕜 𝕜'
@NormedCommRing.toSeminormedCommRing : {α : Type u_1} → [β : NormedCommRing α] → SeminormedCommRing α
@NormedField.toField : {α : Type u_1} → [self : NormedField α] → Field α
NormedSpace : (𝕜 : Type u_1) → (E : Type u_2) → [NormedField 𝕜] → [SeminormedAddCommGroup E] → Type (max u_1 u_2)
@NormedSpace.complexToReal : {E : Type u_1} → [inst : SeminormedAddCommGroup E] → [NormedSpace ℂ E] → NormedSpace ℝ E
@NormedSpace.toModule : {𝕜 : Type u_1} →
  {E : Type u_2} → {inst : NormedField 𝕜} → {inst_1 : SeminormedAddCommGroup E} → [self : NormedSpace 𝕜 E] → Module 𝕜 E
Not : Prop → Prop
@OfNat.ofNat : {α : Type u_1} → (x : ℕ) → [self : OfNat α x] → α
@One.toOfNat1 : {α : Type u_1} → [One α] → OfNat α 1
OnePoint : Type u_1 → Type u_1
@OnePoint.instTopologicalSpace : {X : Type u_1} → [TopologicalSpace X] → TopologicalSpace (OnePoint X)
@OnePoint.some : {X : Type u_1} → X → OnePoint X
OpenPartialHomeomorph : (X : Type u_1) →
  (Y : Type u_2) → [TopologicalSpace X] → [TopologicalSpace Y] → Type (max u_1 u_2)
@OpenPartialHomeomorph.lift_openEmbedding : {X : Type u_1} →
  {X' : Type u_2} →
    {Z : Type u_3} →
      [inst : TopologicalSpace X] →
        [inst_1 : TopologicalSpace X'] →
          [inst_2 : TopologicalSpace Z] →
            [Nonempty Z] →
              {f : X → X'} → OpenPartialHomeomorph X Z → Topology.IsOpenEmbedding f → OpenPartialHomeomorph X' Z
@OpenPartialHomeomorph.symm : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → OpenPartialHomeomorph X Y → OpenPartialHomeomorph Y X
@OpenPartialHomeomorph.toFun' : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → OpenPartialHomeomorph X Y → X → Y
@OpenPartialHomeomorph.toPartialHomeomorph : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → OpenPartialHomeomorph X Y → PartialHomeomorph X Y
@OpenPartialHomeomorph.trans : {X : Type u_1} →
  {Y : Type u_2} →
    {Z : Type u_3} →
      [inst : TopologicalSpace X] →
        [inst_1 : TopologicalSpace Y] →
          [inst_2 : TopologicalSpace Z] →
            OpenPartialHomeomorph X Y → OpenPartialHomeomorph Y Z → OpenPartialHomeomorph X Z
Or : Prop → Prop → Prop
@PartialEquiv.source : {α : Type u_1} → {β : Type u_2} → PartialEquiv α β → Set α
@PartialEquiv.target : {α : Type u_1} → {β : Type u_2} → PartialEquiv α β → Set β
@PartialHomeomorph.toPartialEquiv : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → PartialHomeomorph X Y → PartialEquiv X Y
@PartialOrder.toPreorder : {α : Type u_1} → [self : PartialOrder α] → Preorder α
Pi.Function.module : (I : Type u_1) →
  (α : Type u_2) → (β : Type u_3) → [inst : Semiring α] → [inst_1 : AddCommMonoid β] → [Module α β] → Module α (I → β)
@Pi.addCommGroup : {I : Type u_1} → {f : I → Type u_2} → [(i : I) → AddCommGroup (f i)] → AddCommGroup ((i : I) → f i)
@Pi.addCommMonoid : {I : Type u_1} →
  {f : I → Type u_2} → [(i : I) → AddCommMonoid (f i)] → AddCommMonoid ((i : I) → f i)
@Pi.instAdd : {ι : Type u_1} → {M : ι → Type u_2} → [(i : ι) → Add (M i)] → Add ((i : ι) → M i)
@Pi.instSub : {ι : Type u_1} → {G : ι → Type u_2} → [(i : ι) → Sub (G i)] → Sub ((i : ι) → G i)
@Pi.normedAddCommGroup : {ι : Type u_1} →
  {G : ι → Type u_2} → [Fintype ι] → [(i : ι) → NormedAddCommGroup (G i)] → NormedAddCommGroup ((i : ι) → G i)
@Pi.normedSpace : {𝕜 : Type u_1} →
  [inst : NormedField 𝕜] →
    {ι : Type u_2} →
      {E : ι → Type u_3} →
        [inst_1 : Fintype ι] →
          [inst_2 : (i : ι) → SeminormedAddCommGroup (E i)] →
            [(i : ι) → NormedSpace 𝕜 (E i)] → NormedSpace 𝕜 ((i : ι) → E i)
@Pi.seminormedAddCommGroup : {ι : Type u_1} →
  {G : ι → Type u_2} → [Fintype ι] → [(i : ι) → SeminormedAddCommGroup (G i)] → SeminormedAddCommGroup ((i : ι) → G i)
@Pi.topologicalSpace : {ι : Type u_2} →
  {Y : ι → Type u_1} → [t₂ : (i : ι) → TopologicalSpace (Y i)] → TopologicalSpace ((i : ι) → Y i)
PiLp.instPseudoMetricSpace : (p : ENNReal) →
  {ι : Type u_1} →
    (β : ι → Type u_2) →
      [hp : Fact (1 ≤ p)] → [Fintype ι] → [(i : ι) → PseudoMetricSpace (β i)] → PseudoMetricSpace (PiLp p β)
PiLp.normedAddCommGroup : (p : ENNReal) →
  {ι : Type u_1} →
    (α : ι → Type u_2) →
      [hp : Fact (1 ≤ p)] → [Fintype ι] → [(i : ι) → NormedAddCommGroup (α i)] → NormedAddCommGroup (PiLp p α)
PiLp.normedSpace : (p : ENNReal) →
  (𝕜 : Type u_1) →
    {ι : Type u_2} →
      (β : ι → Type u_3) →
        [hp : Fact (1 ≤ p)] →
          [inst : Fintype ι] →
            [inst_1 : NormedField 𝕜] →
              [inst_2 : (i : ι) → SeminormedAddCommGroup (β i)] →
                [(i : ι) → NormedSpace 𝕜 (β i)] → NormedSpace 𝕜 (PiLp p β)
PiLp.topologicalSpace : (p : ENNReal) →
  {ι : Type u_1} → (β : ι → Type u_2) → [(i : ι) → TopologicalSpace (β i)] → TopologicalSpace (PiLp p β)
@Preorder.toLE : {α : Type u_1} → [self : Preorder α] → LE α
Prod : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Prod.fst : {α : Type u_1} → {β : Type u_2} → α × β → α
@Prod.instAddGroup : {G : Type u_1} → {H : Type u_2} → [AddGroup G] → [AddGroup H] → AddGroup (G × H)
@Prod.mk : {α : Type u_1} → {β : Type u_2} → α → β → α × β
@Prod.snd : {α : Type u_1} → {β : Type u_2} → α × β → β
@PseudoMetricSpace.toUniformSpace : {α : Type u_1} → [self : PseudoMetricSpace α] → UniformSpace α
@Quotient.mk'' : {α : Sort u_1} → {s₁ : Setoid α} → α → Quotient s₁
@QuotientAddGroup.instTopologicalSpace : {G : Type u_1} →
  [TopologicalSpace G] → [inst : AddGroup G] → (N : AddSubgroup G) → TopologicalSpace (G ⧸ N)
@QuotientAddGroup.mk : {α : Type u_1} → [inst : AddGroup α] → {s : AddSubgroup α} → α → α ⧸ s
@RCLike.toInnerProductSpaceReal : {𝕜 : Type u_1} → [inst : RCLike 𝕜] → InnerProductSpace ℝ 𝕜
@RCLike.toNormedAlgebra : {K : semiOutParam (Type u_1)} → [self : RCLike K] → NormedAlgebra ℝ K
ℝ : Type
Real.commRing : CommRing ℝ
Real.denselyNormedField : DenselyNormedField ℝ
Real.exp : ℝ → ℝ
Real.instAdd : Add ℝ
Real.instAddCommGroup : AddCommGroup ℝ
Real.instAddCommMonoid : AddCommMonoid ℝ
Real.instAddGroup : AddGroup ℝ
Real.instDivInvMonoid : DivInvMonoid ℝ
Real.instDivisionRing : DivisionRing ℝ
Real.instIntCast : IntCast ℝ
Real.instInv : Inv ℝ
Real.instLE : LE ℝ
Real.instLT : LT ℝ
Real.instMin : Min ℝ
Real.instMonoid : Monoid ℝ
Real.instMul : Mul ℝ
Real.instNatCast : NatCast ℝ
Real.instNeg : Neg ℝ
Real.instOne : One ℝ
Real.instPreorder : Preorder ℝ
Real.instRCLike : RCLike ℝ
Real.instSub : Sub ℝ
Real.instZero : Zero ℝ
Real.lattice : Lattice ℝ
Real.log : ℝ → ℝ
Real.normedAddCommGroup : NormedAddCommGroup ℝ
Real.normedCommRing : NormedCommRing ℝ
Real.normedField : NormedField ℝ
Real.pi : ℝ
Real.pseudoMetricSpace : PseudoMetricSpace ℝ
Real.semiring : Semiring ℝ
@Ring.toAddGroupWithOne : {R : Type u_1} → [self : Ring R] → AddGroupWithOne R
@Ring.toSemiring : {R : Type u_1} → [self : Ring R] → Semiring R
RingHom.id : (α : Type u_1) → [inst : NonAssocSemiring α] → α →+* α
@RingHomCompTriple.ids : ∀ {R₁ : Type u_1} {R₂ : Type u_2} [inst : Semiring R₁] [inst_1 : Semiring R₂]
  {σ₁₂ : R₁ →+* R₂}, RingHomCompTriple (RingHom.id R₁) σ₁₂ σ₁₂
@RingHomInvPair.ids : ∀ {R₁ : Type u_1} [inst : Semiring R₁], RingHomInvPair (RingHom.id R₁) (RingHom.id R₁)
@RingHomSurjective.ids : ∀ {R₁ : Type u_1} [inst : Semiring R₁], RingHomSurjective (RingHom.id R₁)
@SMulZeroClass.toSMul : {M : Type u_1} → {A : Type u_2} → {inst : Zero A} → [self : SMulZeroClass M A] → SMul M A
SecondCountableTopology : (α : Type u_1) → [t : TopologicalSpace α] → Prop
@Semifield.toCommSemiring : {K : Type u_1} → [self : Semifield K] → CommSemiring K
@Semifield.toDivisionSemiring : {K : Type u_1} → [self : Semifield K] → DivisionSemiring K
@SeminormedAddCommGroup.toAddCommGroup : {E : Type u_1} → [self : SeminormedAddCommGroup E] → AddCommGroup E
@SeminormedAddCommGroup.toIsTopologicalAddGroup : ∀ {E : Type u_1} [inst : SeminormedAddCommGroup E],
  IsTopologicalAddGroup E
@SeminormedAddCommGroup.toNormedAddTorsor : {V : Type u_1} → [inst : SeminormedAddCommGroup V] → NormedAddTorsor V V
@SeminormedAddCommGroup.toPseudoMetricSpace : {E : Type u_1} → [self : SeminormedAddCommGroup E] → PseudoMetricSpace E
@SeminormedCommRing.toNonUnitalSeminormedCommRing : {α : Type u_1} →
  [β : SeminormedCommRing α] → NonUnitalSeminormedCommRing α
@SeminormedCommRing.toSeminormedRing : {α : Type u_1} → [self : SeminormedCommRing α] → SeminormedRing α
@SeminormedRing.toPseudoMetricSpace : {α : Type u_1} → [self : SeminormedRing α] → PseudoMetricSpace α
@SeminormedRing.toRing : {α : Type u_1} → [self : SeminormedRing α] → Ring α
@Semiring.toModule : {R : Type u_1} → [inst : Semiring R] → Module R R
@Semiring.toMonoid : {α : Type u_1} → [self : Semiring α] → Monoid α
@Semiring.toNonAssocSemiring : {α : Type u_1} → [self : Semiring α] → NonAssocSemiring α
Set : Type u_1 → Type u_1
@Set.Elem : {α : Type u_1} → Set α → Type u_1
@Set.Icc : {α : Type u_1} → [Preorder α] → α → α → Set α
@Set.Ioo : {α : Type u_1} → [Preorder α] → α → α → Set α
@Set.image : {α : Type u_1} → {β : Type u_2} → (α → β) → Set α → Set β
@Set.instCompl : {α : Type u_1} → Compl (Set α)
@Set.instLE : {α : Type u_1} → LE (Set α)
@Set.instMembership : {α : Type u_1} → Membership α (Set α)
@Set.instSingletonSet : {α : Type u_1} → Singleton α (Set α)
@Set.instUnion : {α : Type u_1} → Union (Set α)
@Set.ofPred : {α : Type u_1} → (α → Prop) → Set α
@Set.preimage : {α : Type u_1} → {β : Type u_2} → (α → β) → Set β → Set α
@Set.range : {α : Type u_1} → {ι : Sort u_2} → (ι → α) → Set α
@Set.univ : {α : Type u_1} → Set α
@SetLike.coe : {A : Type u_1} → {B : outParam (Type u_2)} → [self : SetLike A B] → A → Set B
@SetLike.instMembership : {A : Type u_1} → {B : Type u_2} → [i : SetLike A B] → Membership B A
@singleton : {α : outParam (Type u_1)} → {β : Type u_2} → [self : Singleton α β] → α → β
@SubNegMonoid.toAddMonoid : {G : Type u_1} → [self : SubNegMonoid G] → AddMonoid G
@SubNegMonoid.toSub : {G : Type u_1} → [self : SubNegMonoid G] → Sub G
@SubNegZeroMonoid.toNegZeroClass : {G : Type u_1} → [self : SubNegZeroMonoid G] → NegZeroClass G
Subgroup : (G : Type u_1) → [Group G] → Type u_1
@Subgroup.instSetLike : {G : Type u_1} → [inst : Group G] → SetLike (Subgroup G) G
@Subgroup.toGroup : {G : Type u_1} → [inst : Group G] → (H : Subgroup G) → Group ↥H
Submodule : (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [Module R M] → Type u_2
@Submodule.addCommMonoid : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Semiring R] → [inst_1 : AddCommMonoid M] → {module_M : Module R M} → (p : Submodule R M) → AddCommMonoid ↥p
@Submodule.module : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Semiring R] → [inst_1 : AddCommMonoid M] → {module_M : Module R M} → (p : Submodule R M) → Module R ↥p
@Submodule.setLike : {R : Type u_1} →
  {M : Type u_2} → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [inst_2 : Module R M] → SetLike (Submodule R M) M
@SubtractionCommMonoid.toSubtractionMonoid : {G : Type u_1} → [self : SubtractionCommMonoid G] → SubtractionMonoid G
@SubtractionMonoid.toSubNegZeroMonoid : {α : Type u_1} → [SubtractionMonoid α] → SubNegZeroMonoid α
@Subtype : {α : Sort u_1} → (α → Prop) → Sort (max 1 u_1)
@Subtype.mk : {α : Sort u_1} → {p : α → Prop} → (val : α) → p val → Subtype p
@Subtype.val : {α : Sort u_1} → {p : α → Prop} → Subtype p → α
Sum : Type u_1 → Type u_2 → Type (max u_1 u_2)
T2Space : (X : Type u_1) → [TopologicalSpace X] → Prop
@TangentSpace : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              ModelWithCorners 𝕜 E H → {M : Type u_4} → [inst : TopologicalSpace M] → [ChartedSpace H M] → M → Type u_1
@Top.top : {α : Type u_1} → [self : Top α] → α
TopologicalSpace : Type u_1 → Type u_1
TopologicalSpace.Opens : (α : Type u_1) → [TopologicalSpace α] → Type u_1
@TopologicalSpace.Opens.instChartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    [inst : TopologicalSpace H] →
      [inst_1 : TopologicalSpace M] → [ChartedSpace H M] → (s : TopologicalSpace.Opens M) → ChartedSpace H ↥s
@TopologicalSpace.Opens.instPartialOrder : {α : Type u_1} →
  [inst : TopologicalSpace α] → PartialOrder (TopologicalSpace.Opens α)
@TopologicalSpace.Opens.instSetLike : {α : Type u_1} →
  [inst : TopologicalSpace α] → SetLike (TopologicalSpace.Opens α) α
@TopologicalSpace.Opens.isOpen : ∀ {α : Type u_1} [inst : TopologicalSpace α] (U : TopologicalSpace.Opens α), IsOpen ↑U
@TopologicalSpace.Opens.mk : {α : Type u_1} →
  [inst : TopologicalSpace α] → (carrier : Set α) → IsOpen carrier → TopologicalSpace.Opens α
@Topology.IsOpenEmbedding : {X : Type u_1} →
  {Y : Type u_2} → [tX : TopologicalSpace X] → [tY : TopologicalSpace Y] → (X → Y) → Prop
@Topology.IsOpenEmbedding.comp : ∀ {X : Type u_1} {Y : Type u_2} {Z : Type u_3} {f : X → Y} {g : Y → Z}
  [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z],
  Topology.IsOpenEmbedding g → Topology.IsOpenEmbedding f → Topology.IsOpenEmbedding (g ∘ f)
@UniformSpace.toTopologicalSpace : {α : Type u_1} → [self : UniformSpace α] → TopologicalSpace α
@Union.union : {α : Type u_1} → [self : Union α] → α → α → α
UpperHalfPlane : Type
UpperHalfPlane.instTopologicalSpace : TopologicalSpace UpperHalfPlane
MISSING: `W4W1.NativeCircuit`
WithLp.instAddCommGroup : (p : ENNReal) → (V : Type u_1) → [AddCommGroup V] → AddCommGroup (WithLp p V)
WithTop : Type u_1 → Type u_1
@WithTop.one : {α : Type u_1} → [One α] → One (WithTop α)
@WithTop.some : {α : Type u_1} → α → WithTop α
ZMod : ℕ → Type
ZMod.commRing : (n : ℕ) → CommRing (ZMod n)
@ZPow.toPow : {M : Type u_1} → [ZPow M] → Pow M ℤ
@Zero.toOfNat0 : {α : Type u_1} → [Zero α] → OfNat α 0
MISSING: `a176d42dfae114ac1449557619d4c10fcb50d9e6`
@abs : {α : Type u_1} → [Lattice α] → [AddGroup α] → α → α
atlas : (H : Type u_1) →
  [inst : TopologicalSpace H] →
    (M : Type u_2) → [inst_1 : TopologicalSpace M] → [ChartedSpace H M] → Set (OpenPartialHomeomorph M H)
chartAt : (H : Type u_1) →
  [inst : TopologicalSpace H] →
    {M : Type u_2} → [inst_1 : TopologicalSpace M] → [ChartedSpace H M] → M → OpenPartialHomeomorph M H
chartedSpaceSelf : (H : Type u_1) → [inst : TopologicalSpace H] → ChartedSpace H H
contDiffGroupoid : WithTop ℕ∞ →
  {𝕜 : Type u_1} →
    [inst : NontriviallyNormedField 𝕜] →
      {E : Type u_2} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace 𝕜 E] →
            {H : Type u_3} → [inst_3 : TopologicalSpace H] → ModelWithCorners 𝕜 E H → StructureGroupoid H
@continuous_subtype_val : ∀ {X : Type u_1} [inst : TopologicalSpace X] {p : X → Prop}, Continuous Subtype.val
fact_one_le_two_ennreal : Fact (1 ≤ 2)
@id : {α : Sort u_1} → α → α
@inferInstance : {α : Sort u_1} → [i : α] → α
@instAddCommGroupTangentSpace : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              (I : ModelWithCorners 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [inst_5 : ChartedSpace H M] → (_x : M) → AddCommGroup (TangentSpace I _x)
instAddMonoidWithOneENat : AddMonoidWithOne ℕ∞
instAddNat : Add ℕ
instCommCStarAlgebraComplex : CommCStarAlgebra ℂ
@instHAdd : {α : Type u_1} → [Add α] → HAdd α α α
@instHDiv : {α : Type u_1} → [Div α] → HDiv α α α
@instHMul : {α : Type u_1} → [Mul α] → HMul α α α
@instHPow : {α : Type u_1} → {β : Type u_2} → [Pow α β] → HPow α β α
@instHSMul : {α : Type u_1} → {β : Type u_2} → [SMul α β] → HSMul α β β
@instHSub : {α : Type u_1} → [Sub α] → HSub α α α
instInnerProductSpaceRealComplex : InnerProductSpace ℝ ℂ
instLTNat : LT ℕ
@instModuleTangentSpace : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              (I : ModelWithCorners 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] → [inst_5 : ChartedSpace H M] → (_x : M) → Module 𝕜 (TangentSpace I _x)
@instNonUnitalCStarAlgebraForall : {ι : Type u_1} →
  {A : ι → Type u_2} → [Fintype ι] → [(i : ι) → NonUnitalCStarAlgebra (A i)] → NonUnitalCStarAlgebra ((i : ι) → A i)
@instOfNat : {n : ℕ} → OfNat ℤ n
@instOfNatAtLeastTwo : {R : Type u_1} → {n : ℕ} → [NatCast R] → [n.AtLeastTwo] → OfNat R n
instOfNatNat : (n : ℕ) → OfNat ℕ n
@instSMulOfMul : {α : Type u_1} → [Mul α] → SMul α α
instTopENat : Top ℕ∞
@instTopologicalSpaceProd : {X : Type u_1} →
  {Y : Type u_2} → [t₁ : TopologicalSpace X] → [t₂ : TopologicalSpace Y] → TopologicalSpace (X × Y)
@instTopologicalSpaceQuotient : {X : Type u_1} →
  {s : Setoid X} → [t : TopologicalSpace X] → TopologicalSpace (Quotient s)
@instTopologicalSpaceSubtype : {X : Type u_1} → {p : X → Prop} → [t : TopologicalSpace X] → TopologicalSpace (Subtype p)
@instTopologicalSpaceTangentSpace : {𝕜 : Type u_2} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_1} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              (I : ModelWithCorners 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [inst_5 : ChartedSpace H M] → (_x : M) → TopologicalSpace (TangentSpace I _x)
@ite : {α : Sort u_1} → (c : Prop) → [h : Decidable c] → α → α → α
@mfderiv : {𝕜 : Type u_1} →
  [inst : NontriviallyNormedField 𝕜] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace 𝕜 E] →
          {H : Type u_3} →
            [inst_3 : TopologicalSpace H] →
              (I : ModelWithCorners 𝕜 E H) →
                {M : Type u_4} →
                  [inst_4 : TopologicalSpace M] →
                    [inst_5 : ChartedSpace H M] →
                      {E' : Type u_5} →
                        [inst_6 : NormedAddCommGroup E'] →
                          [inst_7 : NormedSpace 𝕜 E'] →
                            {H' : Type u_6} →
                              [inst_8 : TopologicalSpace H'] →
                                (I' : ModelWithCorners 𝕜 E' H') →
                                  {M' : Type u_7} →
                                    [inst_9 : TopologicalSpace M'] →
                                      [inst_10 : ChartedSpace H' M'] →
                                        (f : M → M') → (x : M) → TangentSpace I x →L[𝕜] TangentSpace I' (f x)
@mfderiv_comp : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
  [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type u_4}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] {E' : Type u_5} [inst_6 : NormedAddCommGroup E']
  [inst_7 : NormedSpace 𝕜 E'] {H' : Type u_6} [inst_8 : TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type u_7} [inst_9 : TopologicalSpace M'] [inst_10 : ChartedSpace H' M'] {E'' : Type u_8}
  [inst_11 : NormedAddCommGroup E''] [inst_12 : NormedSpace 𝕜 E''] {H'' : Type u_9} [inst_13 : TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type u_10} [inst_14 : TopologicalSpace M''] [inst_15 : ChartedSpace H'' M'']
  {f : M → M'} (x : M) {g : M' → M''},
  MDiffAt g (f x) → MDiffAt f x → mfderiv% (g ∘ f) x = mfderiv% g (f x) ∘SL mfderiv% f x
modelWithCornersSelf : (𝕜 : Type u_1) →
  [inst : NontriviallyNormedField 𝕜] →
    (E : Type u_2) → [inst_1 : NormedAddCommGroup E] → [inst_2 : NormedSpace 𝕜 E] → ModelWithCorners 𝕜 E E
@nhds : {X : Type u_1} → [TopologicalSpace X] → X → Filter X
```

## Re-run at ebaca7bc (second seat, 2026-10-29)

Same method and the same 587 names (re-extracted from the `dependencies` fields of the current ledger,
SHA-256 `6695e763…b04b0d0`: identical name sets per record), `#check @name` against `ebaca7bc` plus the new
C6-N11 module. 585 resolve, 2 tokens are not declarations (`W4W1.NativeCircuit`, a module;
`a176d42d…`, a commit hash). The 568 types recorded above are unchanged byte for byte; the 17 former
C5-tail waits now resolve with these types (verbatim):

```text
Center.Native.Complex.CuspFilling.NativeAttachment : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
@Center.Native.Complex.CuspFilling.NativeAttachment.filling : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.CuspFilling.NativeAttachment c hc → Center.Native.Complex.C5CorrectedFilling c hc
@Center.Native.Complex.CuspFilling.NativeAttachment.map : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.CuspFilling.NativeAttachment c hc) →
      ↥(Center.Native.Complex.CuspFilling.nativeEndOpen self.radius) ≃ₜ { x // ↑(self.filling.height x) ≠ 0 }
@Center.Native.Complex.CuspFilling.NativeAttachment.projection : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.CuspFilling.NativeAttachment c hc) → self.filling.Space → Center.Native.CompactBase
@Center.Native.Complex.CuspFilling.NativeAttachment.radius : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.CuspFilling.NativeAttachment c hc → ℝ
Center.Native.Complex.CuspFilling.NativeFilledComparison : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
@Center.Native.Complex.CuspFilling.NativeFilledComparison.annulus : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.CuspFilling.NativeFilledComparison c hc → Center.Native.Complex.NativeAnnularParameters c
@Center.Native.Complex.CuspFilling.NativeFilledComparison.attachment : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.CuspFilling.NativeFilledComparison c hc →
      Center.Native.Complex.CuspFilling.NativeAttachment c hc
@Center.Native.Complex.CuspFilling.NativeFilledComparison.comparison : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) →
      Center.Native.Complex.NativeFilledNeighborhood self.attachment.filling.radius ≃ₜ self.attachment.filling.Space
Center.Native.Complex.CuspFilling.commonHeightCollarRadius : ↑Center.Native.Collar → ↑Center.Native.Collar
Center.Native.Complex.CuspFilling.commonHeightRadius : ℝ → ℝ
Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit : Filter.Tendsto (fun t => -2 * Real.pi / Real.log t)
  (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
Center.Native.Complex.CuspFilling.commonHeightScalar_exists : ∀ (a b : ℝ),
  0 < a →
    a < b →
      b < 1 →
        ∃ F,
          (∀ (r : ↑Center.Native.Collar), ↑r ≤ a → F r = Center.Native.Complex.CuspFilling.commonHeightCollarRadius r) ∧
            ∀ (r : ↑Center.Native.Collar), b ≤ ↑r → F r = r
Center.Native.Complex.CuspFilling.nativeEndOpen : ℝ → TopologicalSpace.Opens Center.Native.OpenCenter
Center.Native.Complex.CuspFilling.native_attachment_exists : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c), Nonempty (Center.Native.Complex.CuspFilling.NativeAttachment c hc)
Center.Native.Complex.CuspFilling.native_filled_comparison_exists : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c),
  Nonempty (Center.Native.Complex.CuspFilling.NativeFilledComparison c hc)
Center.Native.Complex.CuspFilling.native_regluing : ∀ (F : ↑Center.Native.Collar ≃ₜ ↑Center.Native.Collar),
  (∀ (r : ↑Center.Native.Collar), 1 / 2 < ↑r → F r = r) →
    have D := Center.Native.toricCuspCap;
    have ψ := (Homeomorph.refl Center.Native.MappingTorus).prodCongr F;
    ∃ K H,
      (∀ (p : Center.Native.MappingTorus × ↑Center.Native.Collar), K (D.cuspEnd p) = D.cuspEnd (p.1, F.symm p.2)) ∧
        (∀ x ∉ D.cuspEnd '' {p | ↑p.2 ≤ 1 / 2}, K x = x) ∧
          (∀ (x : Center.Native.OpenCenter), H (D.inclusion 0 x) = Glue.inl D.cuspEnd (D.shearedCollar 0 ∘ ⇑ψ) (K x)) ∧
            ∀ (y : D.Cap), H (D.capInclusion 0 y) = Glue.inr D.cuspEnd (D.shearedCollar 0 ∘ ⇑ψ) y
```
