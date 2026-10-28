# C4 Stage 6 — actual supplier signatures at 729e943e

Verbatim types (`ppExpr` of the constant at the seat head) of all 909 supplier declarations quoted in the frozen C4 ledger §3 supplier register (SHA-256 `4b7202d6…abdb20a`). Comparison method and result: see `COMPLEX-C4-STAGE6.md`, section "Actual supplier signatures".

```text
Center.Native.Complex.AdmissibleConstant : ℂ → Prop

Center.Native.Complex.ClosedTarget : Type

Center.Native.Complex.CuspRegular : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.FirstAffineCondition : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.HomogeneousCondition : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.NativeOpenFibre : UpperHalfPlane → Type

Center.Native.Complex.NormalizedSecondAffineCondition : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.PeriodInput : Type

Center.Native.Complex.PeriodInput.covariance : ∀ (self : Center.Native.Complex.PeriodInput) (g : Center.Native.Γ),
  ComplexGeometry.Covariant self.periods self.periods (fun z => g • z) (Center.Native.Complex.monodromy g)

Center.Native.Complex.PeriodInput.ctorIdx : Center.Native.Complex.PeriodInput → ℕ

Center.Native.Complex.PeriodInput.mk : (periods :
    ComplexGeometry.HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
      Center.Native.Complex.realForm) →
  (∀ (g : Center.Native.Γ),
      ComplexGeometry.Covariant periods periods (fun z => g • z) (Center.Native.Complex.monodromy g)) →
    Center.Native.Complex.PeriodInput

Center.Native.Complex.PeriodInput.noConfusionType : Sort u → Center.Native.Complex.PeriodInput → Center.Native.Complex.PeriodInput → Sort u

Center.Native.Complex.PeriodInput.periods : Center.Native.Complex.PeriodInput →
  ComplexGeometry.HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas Center.Native.Complex.realForm

Center.Native.Complex.PeriodInput.rec : {motive : Center.Native.Complex.PeriodInput → Sort u} →
  ((periods :
        ComplexGeometry.HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
          Center.Native.Complex.realForm) →
      (covariance :
          ∀ (g : Center.Native.Γ),
            ComplexGeometry.Covariant periods periods (fun z => g • z) (Center.Native.Complex.monodromy g)) →
        motive { periods := periods, covariance := covariance }) →
    (t : Center.Native.Complex.PeriodInput) → motive t

Center.Native.Complex.ScalarLiftCondition : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.SecondAffineCondition : (UpperHalfPlane → ℂ) → Prop

Center.Native.Complex.admissibleConstant_iff : ∀ (c : ℂ),
  Center.Native.Complex.AdmissibleConstant c ↔
    ∀ (z : UpperHalfPlane),
      0 <
        Center.Native.Complex.discriminant (Center.Native.Complex.scalarLift z)
          (Center.Native.Complex.firstAffineFunction z) (Center.Native.Complex.shiftedSecond c z)

Center.Native.Complex.admissibleConstant_nonempty_open : {c | Center.Native.Complex.AdmissibleConstant c}.Nonempty ∧
  IsOpen {c | Center.Native.Complex.AdmissibleConstant c} ∧
    ∀ (c : ℂ),
      Center.Native.Complex.AdmissibleConstant c → ∃ d, Center.Native.Complex.AdmissibleConstant d ∧ d.im < c.im

Center.Native.Complex.analyticRealizationOfAtlas : ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) (Center.Native.closedCenter.Space 0) →
  Center.Native.Complex.ClosedTarget

Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane

Center.Native.Complex.baseMk_holomorphic : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts Center.Native.Complex.coarseBaseAtlas.charts
  Center.Native.baseMk

Center.Native.Complex.closedCarrier_eq : Center.Native.closedCenter.Space 0 =
  Glue Center.Native.toricCuspCap.cuspEnd (Center.Native.toricCuspCap.shearedCollar 0)

Center.Native.Complex.coarseBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.BaseOrbifold

Center.Native.Complex.coarseDiscriminant : Center.Native.BaseOrbifold → ℝ

Center.Native.Complex.coarseDiscriminant_continuous : Continuous Center.Native.Complex.coarseDiscriminant

Center.Native.Complex.coarseDiscriminant_cusp_divergence : ∀ (A : ℝ),
  ∃ U,
    IsOpen U ∧
      OnePoint.infty ∈ U ∧ ∀ (z : Center.Native.BaseOrbifold), ↑z ∈ U → A < Center.Native.Complex.coarseDiscriminant z

Center.Native.Complex.coarseDiscriminant_mk : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.coarseDiscriminant (Center.Native.baseMk z) = Center.Native.Complex.nativeDiscriminant z

Center.Native.Complex.constructedCoarseCoordinate : Center.Native.BaseOrbifold ≃ₜ ℂ

Center.Native.Complex.constructedCoarseCoordinate_biholomorphic : ComplexGeometry.Bihol Center.Native.Complex.coarseBaseAtlas.charts ComplexGeometry.complexCharts
  Center.Native.Complex.constructedCoarseCoordinate

Center.Native.Complex.constructedCoarseCoordinate_mk : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.constructedCoarseCoordinate (Center.Native.baseMk z) =
    Center.Native.Complex.nativeCoarseCoordinate z

Center.Native.Complex.constructedDeck_holomorphic : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (g : ↥Center.Native.DeckGroup),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas (Center.Native.Complex.constructedPeriodInput c hc).periods).charts
    (ComplexGeometry.vectorAtlas (Center.Native.Complex.constructedPeriodInput c hc).periods).charts fun p => g • p

Center.Native.Complex.constructedOpenAtlas : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter

Center.Native.Complex.constructedOpen_projection : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c),
  ComplexGeometry.Hol (Center.Native.Complex.constructedOpenAtlas c hc).charts
      Center.Native.Complex.coarseBaseAtlas.charts Center.Native.baseProjection ∧
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas (Center.Native.Complex.constructedPeriodInput c hc).periods).charts
      (Center.Native.Complex.constructedOpenAtlas c hc).charts Center.Native.openCenterMk

Center.Native.Complex.constructedOpen_smooth : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c),
  ComplexGeometry.Smooth (Center.Native.Complex.constructedOpenAtlas c hc).charts
      Center.Native.instChartedSpaceOpenCenter id ∧
    ComplexGeometry.Smooth Center.Native.instChartedSpaceOpenCenter
      (Center.Native.Complex.constructedOpenAtlas c hc).charts id

Center.Native.Complex.constructedPeriodInput : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Center.Native.Complex.PeriodInput

Center.Native.Complex.constructedPeriodInput_equivariant : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (g : Center.Native.Γ) (z : UpperHalfPlane),
  (Center.Native.Complex.constructedPeriodInput c hc).periods.plane (g • z) =
    Submodule.map
      (↑(ComplexGeometry.complexify Center.Native.Complex.realForm Center.Native.Complex.realForm
          (Center.Native.Complex.monodromy g)))
      ((Center.Native.Complex.constructedPeriodInput c hc).periods.plane z)

Center.Native.Complex.constructedPeriodInput_indefinite : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane),
  (∀ x ∈ (Center.Native.Complex.constructedPeriodInput c hc).periods.plane z,
      ∀ y ∈ (Center.Native.Complex.constructedPeriodInput c hc).periods.plane z,
        Center.Native.Complex.nativeForm x y = 0) ∧
    ComplexGeometry.HasHermitianInertia
      (fun x y => Complex.I * Center.Native.Complex.nativeForm ↑x fun i => (starRingEnd ℂ) (↑y i)) 1 1

Center.Native.Complex.constructedPeriodInput_kernel : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane),
  (Center.Native.Complex.constructedPeriodInput c hc).periods.plane z =
    Center.Native.Complex.nativeGraphPlane (Center.Native.Complex.scalarLift z)
      (Center.Native.Complex.firstAffineFunction z) (Center.Native.Complex.shiftedSecond c z)

Center.Native.Complex.constructedPeriodInput_stabilizer : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane) (g : Center.Native.Γ),
  g • z = z →
    Submodule.map
        (↑(ComplexGeometry.complexify Center.Native.Complex.realForm Center.Native.Complex.realForm
            (Center.Native.Complex.monodromy g)))
        ((Center.Native.Complex.constructedPeriodInput c hc).periods.plane z) =
      (Center.Native.Complex.constructedPeriodInput c hc).periods.plane z

Center.Native.Complex.constructedQuotientFrame : (c : ℂ) →
  (hc : Center.Native.Complex.AdmissibleConstant c) →
    ComplexGeometry.QuotientFrame (Center.Native.Complex.constructedPeriodInput c hc).periods

Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ

Center.Native.Complex.cuspExponential_shift : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspExponential (Center.Native.a₀ • z) = Center.Native.Complex.cuspExponential z

Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ

Center.Native.Complex.cuspParameter_formula : ∀ (z : UpperHalfPlane), Center.Native.Complex.cuspParameter z = -2 / (↑z - (1 + ↑√2))

Center.Native.Complex.cuspParameter_holomorphic : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 Center.Native.Complex.cuspParameter

Center.Native.Complex.cuspParameter_positive : ∀ (z : UpperHalfPlane), 0 < (Center.Native.Complex.cuspParameter z).im

Center.Native.Complex.cuspParameter_shift : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspParameter (Center.Native.a₀ • z) = Center.Native.Complex.cuspParameter z + 1

Center.Native.Complex.deck_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput) (g : ↥Center.Native.DeckGroup),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P.periods).charts (ComplexGeometry.vectorAtlas P.periods).charts
    fun p => g • p

Center.Native.Complex.discriminant : ℂ → ℂ → ℂ → ℝ

Center.Native.Complex.discriminant_transform_invariant : ∀ (t u v : ℂ),
  t.im ≠ 0 →
    have p := Center.Native.Complex.firstTransform t u v;
    have q := Center.Native.Complex.secondTransform t u v;
    p.1.im = t.im / Complex.normSq t ∧
      q.1.im = t.im / Complex.normSq t ∧
        Center.Native.Complex.discriminant p.1 p.2.1 p.2.2 = Center.Native.Complex.discriminant t u v ∧
          Center.Native.Complex.discriminant q.1 q.2.1 q.2.2 = Center.Native.Complex.discriminant t u v

Center.Native.Complex.finite_quotient_characters : ∀ (c : ℂ),
  Center.Native.Complex.AdmissibleConstant c →
    ∃ R₁ R₂,
      (∀ (x : Fin 4 → ℂ),
          (Center.Native.Complex.nativePeriodMap
                (Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint)
                (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint)
                (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeFirstPoint))
              ((Matrix.map Center.Native.A₁ Int.cast).mulVec x) =
            R₁
              ((Center.Native.Complex.nativePeriodMap
                  (Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint)
                  (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint)
                  (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeFirstPoint))
                x)) ∧
        (∀ (x : Fin 4 → ℂ),
            (Center.Native.Complex.nativePeriodMap
                  (Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint)
                  (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint)
                  (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeSecondPoint))
                ((Matrix.map Center.Native.A₂ Int.cast).mulVec x) =
              R₂
                ((Center.Native.Complex.nativePeriodMap
                    (Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint)
                    (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint)
                    (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeSecondPoint))
                  x)) ∧
          ∃ e₁ e₂,
            (∀ (v : Fin 2 → ℂ), e₁ (R₁ v) = ![Complex.exp (4 * ↑Real.pi * Complex.I / 3) * e₁ v 0, e₁ v 1]) ∧
              ∀ (v : Fin 2 → ℂ), e₂ (R₂ v) = ![Complex.I * e₂ v 0, e₂ v 1]

Center.Native.Complex.firstAffineFunction : UpperHalfPlane → ℂ

Center.Native.Complex.firstAffineFunction_fixed_values : Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint =
    1 / (1 + ↑ComplexGeometry.modularFirstPoint) ∧
  Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint = (1 + Complex.I) / 2 ∧
    2 -
          6 * (1 - Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint) ^ 2 /
            Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint =
        0 ∧
      -3 -
          6 * Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint ^ 2 /
            Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint =
        0

Center.Native.Complex.firstAffineFunction_root_sign_independent : ∀ (F : UpperHalfPlane → ℂ),
  ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts ComplexGeometry.complexCharts F →
    (∀ (z : UpperHalfPlane), F z ^ 2 = Center.Native.Complex.nativeAuxiliaryG z) →
      ∀ (f : UpperHalfPlane → ℂ),
        Center.Native.Complex.FirstAffineCondition f → f = Center.Native.Complex.firstAffineFunction

Center.Native.Complex.firstAffineFunction_spec : Center.Native.Complex.FirstAffineCondition Center.Native.Complex.firstAffineFunction

Center.Native.Complex.firstAffine_exists_unique : ∃! f, Center.Native.Complex.FirstAffineCondition f

Center.Native.Complex.firstTransform : ℂ → ℂ → ℂ → ℂ × ℂ × ℂ

Center.Native.Complex.first_covariance : ∀ (t u v : ℂ),
  t ≠ 0 →
    Center.Native.Complex.periodMatrix ((t - 1) / t) ((1 - u) / t) (v + 2 - 6 * (1 - u) ^ 2 / t) *
        Matrix.map Center.Native.A₁ Int.cast =
      !![-1 / t, 0; (1 - u) / t, 1] * Center.Native.Complex.periodMatrix t u v

Center.Native.Complex.graphMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ

Center.Native.Complex.graph_determinant : ∀ (t u v : ℂ), ((Center.Native.Complex.graphMatrix t u v).map Complex.im).det = 6 * u.im ^ 2 - t.im * v.im

Center.Native.Complex.graph_nondegenerate : ∀ (t u v : ℂ),
  t.im < 0 →
    0 < Center.Native.Complex.discriminant t u v → IsUnit ((Center.Native.Complex.graphMatrix t u v).map Complex.im).det

Center.Native.Complex.monodromy : Center.Native.Γ → Center.Native.E 4 →L[ℝ] Center.Native.E 4

Center.Native.Complex.monodromy_apply : ∀ (g : Center.Native.Γ) (x : Center.Native.E 4),
  (Center.Native.Complex.monodromy g) x = (Center.Native.paperData.linRepReal g).mulVec x

Center.Native.Complex.nativeAffineQuotientHomeomorph : ComplexGeometry.ConstantAffineQuotient Center.Native.Complex.nativeDeckAffine ≃ₜ Center.Native.OpenCenter

Center.Native.Complex.nativeAffineQuotientHomeomorph_mk : ∀ (p : UpperHalfPlane × Center.Native.E 4),
  Center.Native.Complex.nativeAffineQuotientHomeomorph
      (ComplexGeometry.constantAffineMk Center.Native.Complex.nativeDeckAffine p) =
    Center.Native.openCenterMk p

Center.Native.Complex.nativeAuxiliaryG : UpperHalfPlane → ℂ

Center.Native.Complex.nativeAuxiliaryG_automorphy : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.nativeAuxiliaryG (Center.Native.a₁ • z) =
      Center.Native.Complex.nativeAuxiliaryG z / Center.Native.Complex.scalarLift z ^ 2 ∧
    Center.Native.Complex.nativeAuxiliaryG (Center.Native.a₂ • z) =
      Center.Native.Complex.nativeAuxiliaryG z / Center.Native.Complex.scalarLift z ^ 2

Center.Native.Complex.nativeAuxiliaryG_holomorphic : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts ComplexGeometry.complexCharts
  Center.Native.Complex.nativeAuxiliaryG

Center.Native.Complex.nativeAuxiliaryG_orders : ∀ (z : UpperHalfPlane),
  ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas Center.Native.Complex.nativeAuxiliaryG z =
    if Center.Native.Complex.nativeCoarseCoordinate z = 0 then 4
    else if Center.Native.Complex.nativeCoarseCoordinate z = 1 then 2 else 0

Center.Native.Complex.nativeAuxiliaryRoot : UpperHalfPlane → ℂ

Center.Native.Complex.nativeAuxiliaryRoot_cusp : ∃ ε Y,
  0 < ε ∧
    ∃ v,
      AnalyticOnNhd ℂ v (Metric.ball 0 ε) ∧
        v 0 ≠ 0 ∧
          ∀ (z : UpperHalfPlane),
            Y < (Center.Native.Complex.cuspParameter z).im →
              ‖Center.Native.Complex.cuspExponential z‖ < ε ∧
                Center.Native.Complex.nativeAuxiliaryRoot z =
                  (Center.Native.Complex.cuspExponential z)⁻¹ * v (Center.Native.Complex.cuspExponential z)

Center.Native.Complex.nativeAuxiliaryRoot_exists : ∃ F,
  ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts ComplexGeometry.complexCharts F ∧
    ∀ (z : UpperHalfPlane), F z ^ 2 = Center.Native.Complex.nativeAuxiliaryG z

Center.Native.Complex.nativeAuxiliaryRoot_spec : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts ComplexGeometry.complexCharts
    Center.Native.Complex.nativeAuxiliaryRoot ∧
  (∀ (z : UpperHalfPlane), Center.Native.Complex.nativeAuxiliaryRoot z ^ 2 = Center.Native.Complex.nativeAuxiliaryG z) ∧
    (∀ (z : UpperHalfPlane),
        Center.Native.Complex.nativeAuxiliaryRoot (Center.Native.a₁ • z) =
          -Center.Native.Complex.nativeAuxiliaryRoot z / Center.Native.Complex.scalarLift z) ∧
      (∀ (z : UpperHalfPlane),
          Center.Native.Complex.nativeAuxiliaryRoot (Center.Native.a₂ • z) =
            Center.Native.Complex.nativeAuxiliaryRoot z / Center.Native.Complex.scalarLift z) ∧
        ∀ (z : UpperHalfPlane),
          ComplexGeometry.curveMeromorphicOrder Center.Native.Complex.baseAtlas
              Center.Native.Complex.nativeAuxiliaryRoot z =
            if Center.Native.Complex.nativeCoarseCoordinate z = 0 then 2
            else if Center.Native.Complex.nativeCoarseCoordinate z = 1 then 1 else 0

Center.Native.Complex.nativeCoarseCoordinate : UpperHalfPlane → ℂ

Center.Native.Complex.nativeCoarseCoordinate_holomorphic : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts ComplexGeometry.complexCharts
  Center.Native.Complex.nativeCoarseCoordinate

Center.Native.Complex.nativeCoefficientFrame : RiemannSphere → UpperHalfPlane → ℂ

Center.Native.Complex.nativeCoefficientLine : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas RiemannSphere

Center.Native.Complex.nativeCoefficientLine_iso : ComplexGeometry.LineIso Center.Native.Complex.nativeCoefficientLine (ComplexGeometry.sphereLine (-1))

Center.Native.Complex.nativeCoefficientLine_iso_multiply : ∀ (i : RiemannSphere) (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain i →
    Center.Native.Complex.nativeAuxiliaryRoot z ≠ 0 →
      Center.Native.Complex.nativeCoefficientLine_iso.coefficient false i
          ↑(Center.Native.Complex.nativeCoarseCoordinate z) =
        Center.Native.Complex.nativeCoefficientFrame i z / Center.Native.Complex.nativeAuxiliaryRoot z

Center.Native.Complex.nativeCoefficient_cusp_frame : ∃ i,
  OnePoint.infty ∈ Center.Native.Complex.nativeCoefficientLine.domain i ∧
    ∃ Y,
      ∀ (z : UpperHalfPlane),
        Y < (Center.Native.Complex.cuspParameter z).im →
          Center.Native.Complex.nativeCoefficientFrame i z = 1 ∧ Center.Native.Complex.nativeFirstLocalSolution i z = 0

Center.Native.Complex.nativeCoefficient_finite_frames : ∃ i₁ i₂,
  ↑0 ∈ Center.Native.Complex.nativeCoefficientLine.domain i₁ ∧
    ↑1 ∈ Center.Native.Complex.nativeCoefficientLine.domain i₂ ∧
      ∃ ε,
        0 < ε ∧
          ∃ e₁ e₂,
            AnalyticOnNhd ℂ e₁ (Metric.ball 0 ε) ∧
              AnalyticOnNhd ℂ e₂ (Metric.ball 0 ε) ∧
                (∀ w ∈ Metric.ball 0 ε, e₁ w ≠ 0 ∧ e₂ w ≠ 0) ∧
                  (∀ (z : UpperHalfPlane),
                      ‖Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeFirstPoint z‖ < ε →
                        Center.Native.Complex.nativeCoefficientFrame i₁ z =
                          Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeFirstPoint z ^ 2 *
                            e₁
                              (Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeFirstPoint
                                z)) ∧
                    ∀ (z : UpperHalfPlane),
                      ‖Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeSecondPoint z‖ < ε →
                        Center.Native.Complex.nativeCoefficientFrame i₂ z =
                          Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeSecondPoint z *
                            e₂
                              (Center.Native.Complex.nativeEllipticCoordinate Center.Native.Complex.nativeSecondPoint z)

Center.Native.Complex.nativeCoefficient_frame_overlap : ∀ (i j : RiemannSphere) (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain i →
    ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain j →
      Center.Native.Complex.nativeCoefficientFrame j z =
          Center.Native.Complex.nativeCoefficientLine.change i j ↑(Center.Native.Complex.nativeCoarseCoordinate z) *
            Center.Native.Complex.nativeCoefficientFrame i z ∧
        Center.Native.Complex.nativeFirstLocalSolution j z - Center.Native.Complex.nativeFirstLocalSolution i z =
          Center.Native.Complex.nativeFirstTorsor.shift i j ↑(Center.Native.Complex.nativeCoarseCoordinate z) *
            Center.Native.Complex.nativeCoefficientFrame i z

Center.Native.Complex.nativeCuspHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane

Center.Native.Complex.nativeCuspHomeomorph_apply : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCuspHomeomorph z) = Center.Native.Complex.cuspParameter z ∧
    Center.Native.Complex.nativeTriangle.cusp z = Center.Native.Complex.nativeCuspHomeomorph z

Center.Native.Complex.nativeCuspHomeomorph_biholomorphic : ComplexGeometry.Bihol Center.Native.Complex.baseAtlas.charts Center.Native.Complex.baseAtlas.charts
  Center.Native.Complex.nativeCuspHomeomorph

Center.Native.Complex.nativeCusp_primitive : ∀ (g : Center.Native.Γ) (t : ℝ),
  (∀ (z : UpperHalfPlane), Center.Native.Complex.cuspParameter (g • z) = Center.Native.Complex.cuspParameter z + ↑t) ↔
    ∃ n, g = Center.Native.a₀ ^ n ∧ t = ↑n

Center.Native.Complex.nativeDeckAffine : ComplexGeometry.ConstantAffineAction Center.Native.Complex.baseAtlas (Center.Native.E 4)
  ↥Center.Native.paperData.DeckGroup

Center.Native.Complex.nativeDeckAffine_coordinates : ∀ (g : ↥Center.Native.paperData.DeckGroup) (z : UpperHalfPlane) (x : Center.Native.E 4),
  ↑g (z, x) =
      (Center.Native.Complex.nativeDeckProjection g • z,
        (Center.Native.Complex.nativeDeckAffine.linear g) x + Center.Native.Complex.nativeDeckAffine.shift g) ∧
    ↑(Center.Native.Complex.nativeDeckAffine.linear g) =
      Center.Native.Complex.monodromy (Center.Native.Complex.nativeDeckProjection g)

Center.Native.Complex.nativeDeckBaseAction : MulAction (↥Center.Native.paperData.DeckGroup) UpperHalfPlane

Center.Native.Complex.nativeDeckProjection : ↥Center.Native.paperData.DeckGroup →* Center.Native.Γ

Center.Native.Complex.nativeDeck_exact_kernel : Function.Surjective ⇑Center.Native.Complex.nativeDeckProjection ∧
  ∀ (g : ↥Center.Native.paperData.DeckGroup),
    Center.Native.Complex.nativeDeckProjection g = 1 ↔ ∃ v, ↑g = Center.Native.translationHomeo v

Center.Native.Complex.nativeDeck_free_proper : IsCancelSMul (↥Center.Native.paperData.DeckGroup) (UpperHalfPlane × Center.Native.E 4) ∧
  ProperlyDiscontinuousSMul (↥Center.Native.paperData.DeckGroup) (UpperHalfPlane × Center.Native.E 4)

Center.Native.Complex.nativeDerivativeRatio : UpperHalfPlane → ℂ

Center.Native.Complex.nativeDiscriminant : UpperHalfPlane → ℝ

Center.Native.Complex.nativeDiscriminantMinimum : ℝ

Center.Native.Complex.nativeDiscriminant_invariant : ∀ (g : Center.Native.Γ) (z : UpperHalfPlane),
  Center.Native.Complex.nativeDiscriminant (g • z) = Center.Native.Complex.nativeDiscriminant z

Center.Native.Complex.nativeDiscriminant_minimum_exists : ∃ z, ∀ (w : UpperHalfPlane), Center.Native.Complex.nativeDiscriminant z ≤ Center.Native.Complex.nativeDiscriminant w

Center.Native.Complex.nativeDiscriminant_uniform_divergence : ∀ (A : ℝ),
  ∃ Y,
    ∀ (z : UpperHalfPlane),
      Y < (Center.Native.Complex.cuspParameter z).im → A < Center.Native.Complex.nativeDiscriminant z

Center.Native.Complex.nativeEllipticCoordinate : UpperHalfPlane → UpperHalfPlane → ℂ

Center.Native.Complex.nativeExactExtension : ComplexGeometry.ExactLatticeExtension Center.Native.Complex.nativeDeckAffine Center.Native.Complex.nativeFullLattice

Center.Native.Complex.nativeExactExtension_project : Center.Native.Complex.nativeExactExtension.project = Center.Native.Complex.nativeDeckProjection

Center.Native.Complex.nativeFirstLocalSolution : RiemannSphere → UpperHalfPlane → ℂ

Center.Native.Complex.nativeFirstMobius : ℂ → ℂ

Center.Native.Complex.nativeFirstPoint : UpperHalfPlane

Center.Native.Complex.nativeFirstSectionEquiv : { f // Center.Native.Complex.FirstAffineCondition f } ≃
  ComplexGeometry.TorsorSection Center.Native.Complex.nativeFirstTorsor

Center.Native.Complex.nativeFirstSectionEquiv_apply : ∀ (f : { f // Center.Native.Complex.FirstAffineCondition f }) (i : RiemannSphere) (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain i →
    ↑f z =
      Center.Native.Complex.nativeFirstLocalSolution i z +
        (Center.Native.Complex.nativeFirstSectionEquiv f).coefficient i
            ↑(Center.Native.Complex.nativeCoarseCoordinate z) *
          Center.Native.Complex.nativeCoefficientFrame i z

Center.Native.Complex.nativeFirstTorsor : ComplexGeometry.AffineLineTorsor Center.Native.Complex.nativeCoefficientLine

Center.Native.Complex.nativeForm : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ

Center.Native.Complex.nativeForm_invariant : ∀ (x y : Fin 4 → ℂ),
  Center.Native.Complex.nativeForm ((Matrix.map Center.Native.A₁ Int.cast).mulVec x)
        ((Matrix.map Center.Native.A₁ Int.cast).mulVec y) =
      Center.Native.Complex.nativeForm x y ∧
    Center.Native.Complex.nativeForm ((Matrix.map Center.Native.A₂ Int.cast).mulVec x)
        ((Matrix.map Center.Native.A₂ Int.cast).mulVec y) =
      Center.Native.Complex.nativeForm x y

Center.Native.Complex.nativeFullLattice : Submodule ℤ (Center.Native.E 4)

Center.Native.Complex.nativeFullLattice_discrete : DiscreteTopology ↥Center.Native.Complex.nativeFullLattice

Center.Native.Complex.nativeFullLattice_full : IsZLattice ℝ Center.Native.Complex.nativeFullLattice

Center.Native.Complex.nativeFullLattice_mem : ∀ (x : Center.Native.E 4), x ∈ Center.Native.Complex.nativeFullLattice ↔ ∃ v, Center.Native.realVec v = x

Center.Native.Complex.nativeGraphFrame : (t u v : ℂ) → (Fin 2 → ℂ) ≃ₗ[ℂ] ↥(Center.Native.Complex.nativeGraphPlane t u v)

Center.Native.Complex.nativeGraphFrame_apply : ∀ (t u v : ℂ) (x : Fin 2 → ℂ),
  ↑((Center.Native.Complex.nativeGraphFrame t u v) x) = ![x 0, x 1, -6 * u * x 0 - t * x 1, -v * x 0 - u * x 1]

Center.Native.Complex.nativeGraphPlane : ℂ → ℂ → ℂ → Submodule ℂ (Fin 4 → ℂ)

Center.Native.Complex.nativeHomogeneousSectionEquiv : { f // Center.Native.Complex.HomogeneousCondition f } ≃
  ComplexGeometry.LineSection Center.Native.Complex.nativeCoefficientLine

Center.Native.Complex.nativeHomogeneousSectionEquiv_apply : ∀ (f : { f // Center.Native.Complex.HomogeneousCondition f }) (i : RiemannSphere) (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain i →
    ↑f z =
      (Center.Native.Complex.nativeHomogeneousSectionEquiv f).coefficient i
          ↑(Center.Native.Complex.nativeCoarseCoordinate z) *
        Center.Native.Complex.nativeCoefficientFrame i z

Center.Native.Complex.nativeLastPlane : Submodule ℤ (Fin 4 → ℤ)

Center.Native.Complex.nativeLastPlane_primitive : ∀ (k : ℤ) (x : Fin 4 → ℤ),
  k ≠ 0 → k • x ∈ Center.Native.Complex.nativeLastPlane → x ∈ Center.Native.Complex.nativeLastPlane

Center.Native.Complex.nativeMatrixInput : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c →
    ComplexGeometry.QuotientMatrixInput Center.Native.Complex.baseAtlas Center.Native.Complex.realForm

Center.Native.Complex.nativeNilpotent : Matrix (Fin 4) (Fin 4) ℤ

Center.Native.Complex.nativeNilpotent_exact : (Matrix.toLin' Center.Native.Complex.nativeNilpotent).range = Center.Native.Complex.nativeLastPlane ∧
  (Matrix.toLin' Center.Native.Complex.nativeNilpotent).ker = Center.Native.Complex.nativeLastPlane ∧
    (Function.Surjective fun x =>
        (Center.Native.Complex.nativeNilpotent.mulVec x 2, Center.Native.Complex.nativeNilpotent.mulVec x 3)) ∧
      ∀ (x : Fin 4 → ℤ), Center.Native.Complex.nativeNilpotent.mulVec x = ![0, 0, x 1, -x 0]

Center.Native.Complex.nativeOpenFibreHomeomorph : (z : UpperHalfPlane) →
  ComplexGeometry.ResidualLatticeFibre Center.Native.Complex.nativeDeckAffine Center.Native.Complex.nativeFullLattice
      Center.Native.Complex.nativeExactExtension z ≃ₜ
    Center.Native.Complex.NativeOpenFibre z

Center.Native.Complex.nativeOpenFibreHomeomorph_mk : ∀ (z : UpperHalfPlane) (v : Center.Native.E 4),
  ↑((Center.Native.Complex.nativeOpenFibreHomeomorph z)
        (ComplexGeometry.residualLatticeMk Center.Native.Complex.nativeDeckAffine
          Center.Native.Complex.nativeFullLattice Center.Native.Complex.nativeExactExtension z v)) =
    Center.Native.openCenterMk (z, v)

Center.Native.Complex.nativeOpenFibreTopology : (z : UpperHalfPlane) → TopologicalSpace (Center.Native.Complex.NativeOpenFibre z)

Center.Native.Complex.nativeOpenFibre_complex : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane),
  ∃ a,
    CompactSpace (Center.Native.Complex.NativeOpenFibre z) ∧
      ComplexGeometry.Hol a.charts (Center.Native.Complex.constructedOpenAtlas c hc).charts Subtype.val ∧
        IsCancelSMul (↥(MulAction.stabilizer Center.Native.Γ z))
            (Center.Native.E 4 ⧸ Center.Native.Complex.nativeFullLattice) ∧
          ∃ b, ComplexGeometry.Bihol b.charts a.charts (Center.Native.Complex.nativeOpenFibreHomeomorph z)

Center.Native.Complex.nativeOrderedRealPeriodMatrix : ℂ → ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℝ

Center.Native.Complex.nativePeriodMap : ℂ → ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ

Center.Native.Complex.nativePeriodMap_apply : ∀ (t u v : ℂ) (x : Fin 4 → ℂ),
  (Center.Native.Complex.nativePeriodMap t u v) x = (Center.Native.Complex.periodMatrix t u v).mulVec x

Center.Native.Complex.nativeReflectionS : ℂ → ℂ

Center.Native.Complex.nativeReflectionU : ℂ → ℂ

Center.Native.Complex.nativeReflectionV : ℂ → ℂ

Center.Native.Complex.nativeRootSection : ComplexGeometry.MeromorphicLineSection Center.Native.Complex.nativeCoefficientLine

Center.Native.Complex.nativeRootSection_divisor : ∀ (x : RiemannSphere),
  (x = OnePoint.infty →
      ComplexGeometry.lineSectionDivisor Center.Native.Complex.nativeCoefficientLine
          Center.Native.Complex.nativeRootSection x =
        -1) ∧
    (x ≠ OnePoint.infty →
      ComplexGeometry.lineSectionDivisor Center.Native.Complex.nativeCoefficientLine
          Center.Native.Complex.nativeRootSection x =
        0)

Center.Native.Complex.nativeRootSection_upstairs : ∀ (i : RiemannSphere) (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCoarseCoordinate z) ∈ Center.Native.Complex.nativeCoefficientLine.domain i →
    Center.Native.Complex.nativeRootSection.coefficient i ↑(Center.Native.Complex.nativeCoarseCoordinate z) *
        Center.Native.Complex.nativeCoefficientFrame i z =
      Center.Native.Complex.nativeAuxiliaryRoot z

Center.Native.Complex.nativeSecondLine : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas RiemannSphere

Center.Native.Complex.nativeSecondLine_iso : ComplexGeometry.LineIso Center.Native.Complex.nativeSecondLine (ComplexGeometry.sphereLine 0)

Center.Native.Complex.nativeSecondMobius : ℂ → ℂ

Center.Native.Complex.nativeSecondPoint : UpperHalfPlane

Center.Native.Complex.nativeSecondSectionEquiv : { f // Center.Native.Complex.SecondAffineCondition f } ≃
  ComplexGeometry.TorsorSection Center.Native.Complex.nativeSecondTorsor

Center.Native.Complex.nativeSecondTorsor : ComplexGeometry.AffineLineTorsor Center.Native.Complex.nativeSecondLine

Center.Native.Complex.nativeSymmetricPeriod : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ

Center.Native.Complex.nativeSymplecticBasis : ComplexGeometry.SymplecticBasisData Center.Native.Complex.realForm 2

Center.Native.Complex.nativeSymplecticBasis_coordinates : ∀ (v : ComplexGeometry.GraphComplex 2) (x y : Fin 4 → ℂ),
  Center.Native.Complex.nativeSymplecticBasis.complexBasis v = ![v.1 1 / 6, v.1 0, v.2 0, v.2 1] ∧
    (Center.Native.Complex.nativeSymplecticBasis.form x) y = Center.Native.Complex.nativeForm x y

Center.Native.Complex.nativeSymplectic_graph : ∀ (t u v : ℂ),
  ComplexGeometry.symplecticBasisGraph Center.Native.Complex.nativeSymplecticBasis
        (Center.Native.Complex.nativeSymmetricPeriod t u v) =
      Center.Native.Complex.nativeGraphPlane t u v ∧
    Module.finrank ℂ ↥(Center.Native.Complex.nativeGraphPlane t u v) = 2 ∧
      ∀ x ∈ Center.Native.Complex.nativeGraphPlane t u v,
        ∀ y ∈ Center.Native.Complex.nativeGraphPlane t u v, Center.Native.Complex.nativeForm x y = 0

Center.Native.Complex.nativeTriangle : ComplexGeometry.ReflectedTriangle Center.Native.Γ 3 4

Center.Native.Complex.nativeTriangle_chamber : ↑Center.Native.Complex.nativeTriangle.chamber = {z | 0 < (↑z).re ∧ √2 < ‖↑z - 1‖ ∧ ‖↑z + (1 + ↑√2)‖ < 2 * (1 + √2)}

Center.Native.Complex.nativeTriangle_cusp_strip : ∃ Y,
  ∀ (z : UpperHalfPlane),
    Y < (Center.Native.Complex.cuspParameter z).im →
      (z ∈ Center.Native.Complex.nativeTriangle.chamber ↔
        1 / (2 * (1 + √2)) < (Center.Native.Complex.cuspParameter z).re ∧
          (Center.Native.Complex.cuspParameter z).re < 1 / √2)

Center.Native.Complex.nativeTriangle_marking : Center.Native.Complex.nativeTriangle.p₁ = Center.Native.Complex.nativeFirstPoint ∧
  Center.Native.Complex.nativeTriangle.p₂ = Center.Native.Complex.nativeSecondPoint ∧
    Center.Native.Complex.nativeTriangle.g₁ = Center.Native.a₁ ∧
      Center.Native.Complex.nativeTriangle.g₂ = Center.Native.a₂

Center.Native.Complex.nativeTriangle_reflections : ∀ (z : UpperHalfPlane),
  ↑((Center.Native.Complex.nativeTriangle.reflection 0) z) = Center.Native.Complex.nativeReflectionU ↑z ∧
    ↑((Center.Native.Complex.nativeTriangle.reflection 1) z) = Center.Native.Complex.nativeReflectionS ↑z ∧
      ↑((Center.Native.Complex.nativeTriangle.reflection 2) z) = Center.Native.Complex.nativeReflectionV ↑z

Center.Native.Complex.native_affine_shifts : Center.Native.paperData.shift₁ = ![1 / 3, 2 / 3, -4 / 3, 0] ∧
  Center.Native.paperData.shift₂ = ![-1 / 4, -3 / 4, 3 / 4, 0] ∧
    Center.Native.paperData.cuspShift = ![-1 / 12, 1 / 12, -1 / 12, 4 / 12] ∧
      Center.Native.paperData.cuspShift =
        -(Center.Native.realMat Center.Native.M₀).mulVec
            ((Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂ +
              Center.Native.paperData.shift₁)

Center.Native.Complex.native_fixed_point_characters : Center.Native.a₁ • Center.Native.Complex.nativeFirstPoint = Center.Native.Complex.nativeFirstPoint ∧
  Center.Native.a₂ • Center.Native.Complex.nativeSecondPoint = Center.Native.Complex.nativeSecondPoint ∧
    deriv Center.Native.Complex.nativeFirstMobius ↑Center.Native.Complex.nativeFirstPoint =
        Complex.exp (2 * ↑Real.pi * Complex.I / 3) ∧
      deriv Center.Native.Complex.nativeSecondMobius ↑Center.Native.Complex.nativeSecondPoint = Complex.I

Center.Native.Complex.native_generator_formulas : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.a₁ • z) = Center.Native.Complex.nativeFirstMobius ↑z ∧
    ↑(Center.Native.a₂ • z) = Center.Native.Complex.nativeSecondMobius ↑z ∧
      Center.Native.Complex.nativeFirstMobius ↑z =
          Center.Native.Complex.nativeReflectionU (Center.Native.Complex.nativeReflectionS ↑z) ∧
        Center.Native.Complex.nativeSecondMobius ↑z =
          Center.Native.Complex.nativeReflectionS (Center.Native.Complex.nativeReflectionV ↑z)

Center.Native.Complex.native_geometric_inputs : FaithfulSMul Center.Native.Γ UpperHalfPlane ∧
  ProperlyDiscontinuousSMul Center.Native.Γ UpperHalfPlane ∧
    (∀ (z : UpperHalfPlane), ∃ g, g • z ∈ Center.Native.closedTile) ∧
      ∀ (R : ℝ), 1 / 2 ≤ R → Center.Native.HoroballPreciselyInvariant R

Center.Native.Complex.native_hermitian_signature : ∀ (t u v : ℂ),
  t.im < 0 →
    0 < Center.Native.Complex.discriminant t u v →
      ComplexGeometry.HasHermitianInertia
          (fun x y => Complex.I * Center.Native.Complex.nativeForm ↑x fun i => (starRingEnd ℂ) (↑y i)) 1 1 ∧
        IsCompl (Center.Native.Complex.nativeGraphPlane t u v)
          (ComplexGeometry.conjugate Center.Native.Complex.realForm (Center.Native.Complex.nativeGraphPlane t u v))

Center.Native.Complex.native_real_determinant : ∀ (t u v : ℂ),
  (Center.Native.Complex.nativeOrderedRealPeriodMatrix t u v).det = t.im * v.im - 6 * u.im ^ 2 ∧
    (Center.Native.Complex.nativeOrderedRealPeriodMatrix t u v).det =
      -((Center.Native.Complex.graphMatrix t u v).map Complex.im).det

Center.Native.Complex.native_transform_orders : ∀ (t u v : ℂ),
  t.im ≠ 0 →
    (fun p => Center.Native.Complex.firstTransform p.1 p.2.1 p.2.2)^[3] (t, u, v) = (t, u, v) ∧
      (fun p => Center.Native.Complex.secondTransform p.1 p.2.1 p.2.2)^[4] (t, u, v) = (t, u, v)

Center.Native.Complex.native_transform_product : ∀ (t u v : ℂ),
  t ≠ 0 →
    have p := Center.Native.Complex.secondTransform t u v;
    Center.Native.Complex.firstTransform p.1 p.2.1 p.2.2 = (t + 1, u, v - 1)

Center.Native.Complex.openCenterMk_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P.periods).charts (Center.Native.Complex.periodOpenAtlas P).charts
    Center.Native.openCenterMk

Center.Native.Complex.open_projection_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (Center.Native.Complex.periodOpenAtlas P).charts Center.Native.Complex.coarseBaseAtlas.charts
    Center.Native.baseProjection

Center.Native.Complex.open_real_compatible : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Smooth (Center.Native.Complex.periodOpenAtlas P).charts Center.Native.instChartedSpaceOpenCenter id ∧
    ComplexGeometry.Smooth Center.Native.instChartedSpaceOpenCenter (Center.Native.Complex.periodOpenAtlas P).charts id

Center.Native.Complex.periodMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 4) ℂ

Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput → ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter

Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)

Center.Native.Complex.realForm_coordinates : ∀ (x : Center.Native.E 4) (w : Fin 4 → ℂ) (i : Fin 4),
  Center.Native.Complex.realForm.embed x i = ↑(x i) ∧
    Center.Native.Complex.realForm.re w i = (w i).re ∧ Center.Native.Complex.realForm.im w i = (w i).im

Center.Native.Complex.scalarLift : UpperHalfPlane → ℂ

Center.Native.Complex.scalarLift_cusp : ∃ ε Y,
  0 < ε ∧
    ∃ h u,
      AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧
        AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
          u 0 ≠ 0 ∧
            ∀ (z : UpperHalfPlane),
              Y < (Center.Native.Complex.cuspParameter z).im →
                ‖Center.Native.Complex.cuspExponential z‖ < ε ∧
                  Center.Native.Complex.scalarLift z =
                      -Center.Native.Complex.cuspParameter z + h (Center.Native.Complex.cuspExponential z) ∧
                    Complex.exp (-2 * ↑Real.pi * Complex.I * Center.Native.Complex.scalarLift z) =
                      Center.Native.Complex.cuspExponential z * u (Center.Native.Complex.cuspExponential z)

Center.Native.Complex.scalarLift_exists_unique : ∃! t, Center.Native.Complex.ScalarLiftCondition t

Center.Native.Complex.scalarLift_finite_marking : Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint = ↑ComplexGeometry.modularFirstPoint ∧
  Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint = -Complex.I ∧
    ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } Center.Native.Complex.scalarLift
          Center.Native.Complex.nativeFirstPoint =
        1 ∧
      ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } Center.Native.Complex.scalarLift
          Center.Native.Complex.nativeSecondPoint =
        2

Center.Native.Complex.scalarLift_spec : Center.Native.Complex.ScalarLiftCondition Center.Native.Complex.scalarLift

Center.Native.Complex.secondAffineFunction : UpperHalfPlane → ℂ

Center.Native.Complex.secondAffineFunction_spec : Center.Native.Complex.NormalizedSecondAffineCondition Center.Native.Complex.secondAffineFunction

Center.Native.Complex.secondAffine_constant_freedom : ∀ (f : UpperHalfPlane → ℂ),
  Center.Native.Complex.SecondAffineCondition f ↔
    ∃! c, ∀ (z : UpperHalfPlane), f z = Center.Native.Complex.secondAffineFunction z + c

Center.Native.Complex.secondAffine_exists_normalized_unique : ∃! f, Center.Native.Complex.NormalizedSecondAffineCondition f

Center.Native.Complex.secondTransform : ℂ → ℂ → ℂ → ℂ × ℂ × ℂ

Center.Native.Complex.second_covariance : ∀ (t u v : ℂ),
  t ≠ 0 →
    Center.Native.Complex.periodMatrix (-1 / t) (1 + u / t) (v - 3 - 6 * u ^ 2 / t) *
        Matrix.map Center.Native.A₂ Int.cast =
      !![1 / t, 0; -u / t, 1] * Center.Native.Complex.periodMatrix t u v

Center.Native.Complex.shiftedSecond : ℂ → UpperHalfPlane → ℂ

ComplexGeometry.AffineLineTorsor : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → Type (max uI uX)

ComplexGeometry.AffineLineTorsor.cocycle : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.AffineLineTorsor L) (i j k : ι),
  ∀ x ∈ L.domain i,
    x ∈ L.domain j → x ∈ L.domain k → self.shift i j x + L.change i j x * self.shift j k x = self.shift i k x

ComplexGeometry.AffineLineTorsor.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.AffineLineTorsor L → ℕ

ComplexGeometry.AffineLineTorsor.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.AffineLineTorsor L) (i j : ι),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.shift i j) (↑(L.domain i) ∩ ↑(L.domain j))

ComplexGeometry.AffineLineTorsor.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          (shift : ι → ι → X → ℂ) →
            (∀ (i j : ι),
                ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (shift i j)
                  (↑(L.domain i) ∩ ↑(L.domain j))) →
              (∀ (i j k : ι),
                  ∀ x ∈ L.domain i,
                    x ∈ L.domain j → x ∈ L.domain k → shift i j x + L.change i j x * shift j k x = shift i k x) →
                ComplexGeometry.AffineLineTorsor L

ComplexGeometry.AffineLineTorsor.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {L : ComplexGeometry.LineTransition a ι} →
            ComplexGeometry.AffineLineTorsor L →
              {X' : Type uX} →
                [inst' : TopologicalSpace X'] →
                  {a' : ComplexGeometry.Atlas ℂ X'} →
                    {ι' : Type uI} →
                      {L' : ComplexGeometry.LineTransition a' ι'} → ComplexGeometry.AffineLineTorsor L' → Sort u

ComplexGeometry.AffineLineTorsor.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {motive : ComplexGeometry.AffineLineTorsor L → Sort u} →
            ((shift : ι → ι → X → ℂ) →
                (holomorphic :
                    ∀ (i j : ι),
                      ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (shift i j)
                        (↑(L.domain i) ∩ ↑(L.domain j))) →
                  (cocycle :
                      ∀ (i j k : ι),
                        ∀ x ∈ L.domain i,
                          x ∈ L.domain j → x ∈ L.domain k → shift i j x + L.change i j x * shift j k x = shift i k x) →
                    motive { shift := shift, holomorphic := holomorphic, cocycle := cocycle }) →
              (t : ComplexGeometry.AffineLineTorsor L) → motive t

ComplexGeometry.AffineLineTorsor.shift : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.AffineLineTorsor L → ι → ι → X → ℂ

ComplexGeometry.AffineSectionOn : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → (B → B) → (B → V) → Set B → Prop

ComplexGeometry.AffineTorusData : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  {G : Type u} →
                                    [inst : Group G] → [MulAction G B] → Submodule ℤ V → Type (max (max u uB) uV)

ComplexGeometry.AffineTorusData.base_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b

ComplexGeometry.AffineTorusData.covariance : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(self.linear g)

ComplexGeometry.AffineTorusData.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {V : Type uV} →
            {inst_3 : NormedAddCommGroup V} →
              {inst_4 : NormedSpace ℝ V} →
                {W : Type uW} →
                  {inst_5 : NormedAddCommGroup W} →
                    {inst_6 : NormedSpace ℂ W} →
                      {F : Type uF} →
                        {inst_7 : NormedAddCommGroup F} →
                          {inst_8 : NormedSpace ℂ F} →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {G : Type u} →
                                    {inst_9 : Group G} →
                                      {inst_10 : MulAction G B} →
                                        {Λ : Submodule ℤ V} → ComplexGeometry.AffineTorusData P Λ → ℕ

ComplexGeometry.AffineTorusData.lattice : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g : G) (x : V), x ∈ Λ ↔ (self.linear g) x ∈ Λ

ComplexGeometry.AffineTorusData.linear : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} → ComplexGeometry.AffineTorusData P Λ → G → V ≃L[ℝ] V

ComplexGeometry.AffineTorusData.linear_mul : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g h : G) (x : V),
  (self.linear (g * h)) x = (self.linear g) ((self.linear h) x)

ComplexGeometry.AffineTorusData.linear_one : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ), self.linear 1 = ContinuousLinearEquiv.refl ℝ V

ComplexGeometry.AffineTorusData.local_lifts : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g : G) (b : B),
  ∃ U, b ∈ U ∧ ∃ t, ComplexGeometry.AffineSectionOn P (fun b => g • b) t ↑U ∧ ∀ z ∈ U, Λ.mkQ (t z) = self.shift g z

ComplexGeometry.AffineTorusData.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} →
                                          (linear : G → V ≃L[ℝ] V) →
                                            linear 1 = ContinuousLinearEquiv.refl ℝ V →
                                              (∀ (g h : G) (x : V), (linear (g * h)) x = (linear g) ((linear h) x)) →
                                                (lattice : ∀ (g : G) (x : V), x ∈ Λ ↔ (linear g) x ∈ Λ) →
                                                  (shift : G → B → V ⧸ Λ) →
                                                    (∀ (b : B), shift 1 b = 0) →
                                                      (∀ (g h : G) (b : B),
                                                          shift (g * h) b =
                                                            (ComplexGeometry.latticeLinearMap Λ ↑(linear g) ⋯)
                                                                (shift h b) +
                                                              shift g (h • b)) →
                                                        (∀ (g : G),
                                                            ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
                                                          (∀ (g : G),
                                                              ComplexGeometry.Covariant P P (fun b => g • b)
                                                                ↑(linear g)) →
                                                            (∀ (g : G) (b : B),
                                                                ∃ U,
                                                                  b ∈ U ∧
                                                                    ∃ t,
                                                                      ComplexGeometry.AffineSectionOn P (fun b => g • b)
                                                                          t ↑U ∧
                                                                        ∀ z ∈ U, Λ.mkQ (t z) = shift g z) →
                                                              ComplexGeometry.AffineTorusData P Λ

ComplexGeometry.AffineTorusData.noConfusionType : Sort u_1 →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        {F : Type uF} →
                          [inst_7 : NormedAddCommGroup F] →
                            [inst_8 : NormedSpace ℂ F] →
                              {a : ComplexGeometry.Atlas E B} →
                                {R : ComplexGeometry.RealForm V W} →
                                  {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                    {G : Type u} →
                                      [inst_9 : Group G] →
                                        [inst_10 : MulAction G B] →
                                          {Λ : Submodule ℤ V} →
                                            ComplexGeometry.AffineTorusData P Λ →
                                              {B' : Type uB} →
                                                [inst' : TopologicalSpace B'] →
                                                  {E' : Type uE} →
                                                    [inst'_1 : NormedAddCommGroup E'] →
                                                      [inst'_2 : NormedSpace ℂ E'] →
                                                        {V' : Type uV} →
                                                          [inst'_3 : NormedAddCommGroup V'] →
                                                            [inst'_4 : NormedSpace ℝ V'] →
                                                              {W' : Type uW} →
                                                                [inst'_5 : NormedAddCommGroup W'] →
                                                                  [inst'_6 : NormedSpace ℂ W'] →
                                                                    {F' : Type uF} →
                                                                      [inst'_7 : NormedAddCommGroup F'] →
                                                                        [inst'_8 : NormedSpace ℂ F'] →
                                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                                            {R' : ComplexGeometry.RealForm V' W'} →
                                                                              {P' :
                                                                                  ComplexGeometry.HolomorphicPeriodFamily
                                                                                    F' a' R'} →
                                                                                {G' : Type u} →
                                                                                  [inst'_9 : Group G'] →
                                                                                    [inst'_10 : MulAction G' B'] →
                                                                                      {Λ' : Submodule ℤ V'} →
                                                                                        ComplexGeometry.AffineTorusData
                                                                                            P' Λ' →
                                                                                          Sort u_1

ComplexGeometry.AffineTorusData.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} →
                                          {motive : ComplexGeometry.AffineTorusData P Λ → Sort u_1} →
                                            ((linear : G → V ≃L[ℝ] V) →
                                                (linear_one : linear 1 = ContinuousLinearEquiv.refl ℝ V) →
                                                  (linear_mul :
                                                      ∀ (g h : G) (x : V),
                                                        (linear (g * h)) x = (linear g) ((linear h) x)) →
                                                    (lattice : ∀ (g : G) (x : V), x ∈ Λ ↔ (linear g) x ∈ Λ) →
                                                      (shift : G → B → V ⧸ Λ) →
                                                        (shift_one : ∀ (b : B), shift 1 b = 0) →
                                                          (shift_mul :
                                                              ∀ (g h : G) (b : B),
                                                                shift (g * h) b =
                                                                  (ComplexGeometry.latticeLinearMap Λ ↑(linear g) ⋯)
                                                                      (shift h b) +
                                                                    shift g (h • b)) →
                                                            (base_hol :
                                                                ∀ (g : G),
                                                                  ComplexGeometry.Hol a.charts a.charts fun b =>
                                                                    g • b) →
                                                              (covariance :
                                                                  ∀ (g : G),
                                                                    ComplexGeometry.Covariant P P (fun b => g • b)
                                                                      ↑(linear g)) →
                                                                (local_lifts :
                                                                    ∀ (g : G) (b : B),
                                                                      ∃ U,
                                                                        b ∈ U ∧
                                                                          ∃ t,
                                                                            ComplexGeometry.AffineSectionOn P
                                                                                (fun b => g • b) t ↑U ∧
                                                                              ∀ z ∈ U, Λ.mkQ (t z) = shift g z) →
                                                                  motive
                                                                    { linear := linear, linear_one := linear_one,
                                                                      linear_mul := linear_mul, lattice := lattice,
                                                                      shift := shift, shift_one := shift_one,
                                                                      shift_mul := shift_mul, base_hol := base_hol,
                                                                      covariance := covariance,
                                                                      local_lifts := local_lifts }) →
                                              (t : ComplexGeometry.AffineTorusData P Λ) → motive t

ComplexGeometry.AffineTorusData.shift : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} → ComplexGeometry.AffineTorusData P Λ → G → B → V ⧸ Λ

ComplexGeometry.AffineTorusData.shift_mul : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (g h : G) (b : B),
  self.shift (g * h) b = (ComplexGeometry.latticeLinearMap Λ ↑(self.linear g) ⋯) (self.shift h b) + self.shift g (h • b)

ComplexGeometry.AffineTorusData.shift_one : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (self : ComplexGeometry.AffineTorusData P Λ) (b : B), self.shift 1 b = 0

ComplexGeometry.Atlas : (E : Type uE) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u) → [TopologicalSpace X] → Type (max u uE)

ComplexGeometry.Atlas.charts : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X

ComplexGeometry.Atlas.ctorIdx : {E : Type uE} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℂ E} → {X : Type u} → {inst_2 : TopologicalSpace X} → ComplexGeometry.Atlas E X → ℕ

ComplexGeometry.Atlas.manifold : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {X : Type u} [inst_2 : TopologicalSpace X]
  (self : ComplexGeometry.Atlas E X), IsManifold (modelWithCornersSelf ℂ E) 1 X

ComplexGeometry.Atlas.mk : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X

ComplexGeometry.Atlas.noConfusionType : Sort u_1 →
  {E : Type uE} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℂ E] →
        {X : Type u} →
          [inst_2 : TopologicalSpace X] →
            ComplexGeometry.Atlas E X →
              {E' : Type uE} →
                [inst' : NormedAddCommGroup E'] →
                  [inst'_1 : NormedSpace ℂ E'] →
                    {X' : Type u} → [inst'_2 : TopologicalSpace X'] → ComplexGeometry.Atlas E' X' → Sort u_1

ComplexGeometry.Atlas.rec : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u} →
        [inst_2 : TopologicalSpace X] →
          {motive : ComplexGeometry.Atlas E X → Sort u_1} →
            ((charts : ChartedSpace E X) →
                (manifold : IsManifold (modelWithCornersSelf ℂ E) 1 X) →
                  motive { charts := charts, manifold := manifold }) →
              (t : ComplexGeometry.Atlas E X) → motive t

ComplexGeometry.Bihol : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop

ComplexGeometry.BranchDisc : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → (Y → Z) → Z → Type (max (max (uI + 1) uY) uZ)

ComplexGeometry.BranchDisc.Index : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → {p : Y → Z} → {z : Z} → ComplexGeometry.BranchDisc b c p z → Type uI

ComplexGeometry.BranchDisc.covered : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z),
  p ⁻¹' self.target.chart.source = ⋃ i, (self.sheet i).source

ComplexGeometry.BranchDisc.ctorIdx : {Y : Type uY} →
  {inst : TopologicalSpace Y} →
    {Z : Type uZ} →
      {inst_1 : TopologicalSpace Z} →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → {p : Y → Z} → {z : Z} → ComplexGeometry.BranchDisc b c p z → ℕ

ComplexGeometry.BranchDisc.disjoint : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z),
  Pairwise fun i j => Disjoint (self.sheet i).source (self.sheet j).source

ComplexGeometry.BranchDisc.exponent : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} → {z : Z} → (self : ComplexGeometry.BranchDisc b c p z) → self.Index → ℕ

ComplexGeometry.BranchDisc.holomorphic : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  ComplexGeometry.HolOn b.charts ComplexGeometry.complexCharts (↑(self.sheet i)) (self.sheet i).source

ComplexGeometry.BranchDisc.inverse_holomorphic : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  ComplexGeometry.HolOn ComplexGeometry.complexCharts b.charts (↑(self.sheet i).symm) (self.sheet i).target

ComplexGeometry.BranchDisc.mapsTo : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  Set.MapsTo p (self.sheet i).source self.target.chart.source

ComplexGeometry.BranchDisc.mk : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} →
              {z : Z} →
                (target : ComplexGeometry.CenteredCurveChart c z) →
                  (Index : Type uI) →
                    (sheet : Index → OpenPartialHomeomorph Y ℂ) →
                      (exponent : Index → ℕ) →
                        (∀ (i : Index), 0 < exponent i) →
                          (radius : Index → ℝ) →
                            (∀ (i : Index), 0 < radius i) →
                              (∀ (i : Index), radius i ^ exponent i = target.radius) →
                                (∀ (i : Index), (sheet i).target = Metric.ball 0 (radius i)) →
                                  (Pairwise fun i j => Disjoint (sheet i).source (sheet j).source) →
                                    p ⁻¹' target.chart.source = ⋃ i, (sheet i).source →
                                      (∀ (i : Index), Set.MapsTo p (sheet i).source target.chart.source) →
                                        (∀ (i : Index),
                                            ComplexGeometry.HolOn b.charts ComplexGeometry.complexCharts (↑(sheet i))
                                              (sheet i).source) →
                                          (∀ (i : Index),
                                              ComplexGeometry.HolOn ComplexGeometry.complexCharts b.charts
                                                (↑(sheet i).symm) (sheet i).target) →
                                            (∀ (i : Index),
                                                ∀ y ∈ (sheet i).source,
                                                  ↑target.chart (p y) = ↑(sheet i) y ^ exponent i) →
                                              ComplexGeometry.BranchDisc b c p z

ComplexGeometry.BranchDisc.noConfusionType : Sort u →
  {Y : Type uY} →
    [inst : TopologicalSpace Y] →
      {Z : Type uZ} →
        [inst_1 : TopologicalSpace Z] →
          {b : ComplexGeometry.Atlas ℂ Y} →
            {c : ComplexGeometry.Atlas ℂ Z} →
              {p : Y → Z} →
                {z : Z} →
                  ComplexGeometry.BranchDisc b c p z →
                    {Y' : Type uY} →
                      [inst' : TopologicalSpace Y'] →
                        {Z' : Type uZ} →
                          [inst'_1 : TopologicalSpace Z'] →
                            {b' : ComplexGeometry.Atlas ℂ Y'} →
                              {c' : ComplexGeometry.Atlas ℂ Z'} →
                                {p' : Y' → Z'} → {z' : Z'} → ComplexGeometry.BranchDisc b' c' p' z' → Sort u

ComplexGeometry.BranchDisc.positive : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  0 < self.exponent i

ComplexGeometry.BranchDisc.power : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  ∀ y ∈ (self.sheet i).source, ↑self.target.chart (p y) = ↑(self.sheet i) y ^ self.exponent i

ComplexGeometry.BranchDisc.radius : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} → {z : Z} → (self : ComplexGeometry.BranchDisc b c p z) → self.Index → ℝ

ComplexGeometry.BranchDisc.radius_positive : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  0 < self.radius i

ComplexGeometry.BranchDisc.radius_power : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  self.radius i ^ self.exponent i = self.target.radius

ComplexGeometry.BranchDisc.rec : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} →
              {z : Z} →
                {motive : ComplexGeometry.BranchDisc b c p z → Sort u} →
                  ((target : ComplexGeometry.CenteredCurveChart c z) →
                      (Index : Type uI) →
                        (sheet : Index → OpenPartialHomeomorph Y ℂ) →
                          (exponent : Index → ℕ) →
                            (positive : ∀ (i : Index), 0 < exponent i) →
                              (radius : Index → ℝ) →
                                (radius_positive : ∀ (i : Index), 0 < radius i) →
                                  (radius_power : ∀ (i : Index), radius i ^ exponent i = target.radius) →
                                    (sheet_target : ∀ (i : Index), (sheet i).target = Metric.ball 0 (radius i)) →
                                      (disjoint : Pairwise fun i j => Disjoint (sheet i).source (sheet j).source) →
                                        (covered : p ⁻¹' target.chart.source = ⋃ i, (sheet i).source) →
                                          (mapsTo : ∀ (i : Index), Set.MapsTo p (sheet i).source target.chart.source) →
                                            (holomorphic :
                                                ∀ (i : Index),
                                                  ComplexGeometry.HolOn b.charts ComplexGeometry.complexCharts
                                                    (↑(sheet i)) (sheet i).source) →
                                              (inverse_holomorphic :
                                                  ∀ (i : Index),
                                                    ComplexGeometry.HolOn ComplexGeometry.complexCharts b.charts
                                                      (↑(sheet i).symm) (sheet i).target) →
                                                (power :
                                                    ∀ (i : Index),
                                                      ∀ y ∈ (sheet i).source,
                                                        ↑target.chart (p y) = ↑(sheet i) y ^ exponent i) →
                                                  motive
                                                    { target := target, Index := Index, sheet := sheet,
                                                      exponent := exponent, positive := positive, radius := radius,
                                                      radius_positive := radius_positive, radius_power := radius_power,
                                                      sheet_target := sheet_target, disjoint := disjoint,
                                                      covered := covered, mapsTo := mapsTo, holomorphic := holomorphic,
                                                      inverse_holomorphic := inverse_holomorphic, power := power }) →
                    (t : ComplexGeometry.BranchDisc b c p z) → motive t

ComplexGeometry.BranchDisc.sheet : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} → {z : Z} → (self : ComplexGeometry.BranchDisc b c p z) → self.Index → OpenPartialHomeomorph Y ℂ

ComplexGeometry.BranchDisc.sheet_target : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} {p : Y → Z} {z : Z} (self : ComplexGeometry.BranchDisc b c p z) (i : self.Index),
  (self.sheet i).target = Metric.ball 0 (self.radius i)

ComplexGeometry.BranchDisc.target : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {p : Y → Z} → {z : Z} → ComplexGeometry.BranchDisc b c p z → ComplexGeometry.CenteredCurveChart c z

ComplexGeometry.CenteredCurveChart : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → X → Type uX

ComplexGeometry.CenteredCurveChart.center : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x), ↑self.chart x = 0

ComplexGeometry.CenteredCurveChart.chart : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → OpenPartialHomeomorph X ℂ

ComplexGeometry.CenteredCurveChart.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} → {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → ℕ

ComplexGeometry.CenteredCurveChart.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (↑self.chart) self.chart.source

ComplexGeometry.CenteredCurveChart.inverse_holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x),
  ComplexGeometry.HolOn ComplexGeometry.complexCharts a.charts (↑self.chart.symm) self.chart.target

ComplexGeometry.CenteredCurveChart.mem_source : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x), x ∈ self.chart.source

ComplexGeometry.CenteredCurveChart.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {x : X} →
        (chart : OpenPartialHomeomorph X ℂ) →
          x ∈ chart.source →
            ↑chart x = 0 →
              (radius : ℝ) →
                0 < radius →
                  chart.target = Metric.ball 0 radius →
                    ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (↑chart) chart.source →
                      ComplexGeometry.HolOn ComplexGeometry.complexCharts a.charts (↑chart.symm) chart.target →
                        ComplexGeometry.CenteredCurveChart a x

ComplexGeometry.CenteredCurveChart.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {x : X} →
          ComplexGeometry.CenteredCurveChart a x →
            {X' : Type uX} →
              [inst' : TopologicalSpace X'] →
                {a' : ComplexGeometry.Atlas ℂ X'} → {x' : X'} → ComplexGeometry.CenteredCurveChart a' x' → Sort u

ComplexGeometry.CenteredCurveChart.positive : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x), 0 < self.radius

ComplexGeometry.CenteredCurveChart.radius : {X : Type uX} →
  [inst : TopologicalSpace X] → {a : ComplexGeometry.Atlas ℂ X} → {x : X} → ComplexGeometry.CenteredCurveChart a x → ℝ

ComplexGeometry.CenteredCurveChart.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {x : X} →
        {motive : ComplexGeometry.CenteredCurveChart a x → Sort u} →
          ((chart : OpenPartialHomeomorph X ℂ) →
              (mem_source : x ∈ chart.source) →
                (center : ↑chart x = 0) →
                  (radius : ℝ) →
                    (positive : 0 < radius) →
                      (target : chart.target = Metric.ball 0 radius) →
                        (holomorphic :
                            ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (↑chart) chart.source) →
                          (inverse_holomorphic :
                              ComplexGeometry.HolOn ComplexGeometry.complexCharts a.charts (↑chart.symm) chart.target) →
                            motive
                              { chart := chart, mem_source := mem_source, center := center, radius := radius,
                                positive := positive, target := target, holomorphic := holomorphic,
                                inverse_holomorphic := inverse_holomorphic }) →
            (t : ComplexGeometry.CenteredCurveChart a x) → motive t

ComplexGeometry.CenteredCurveChart.target : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {x : X}
  (self : ComplexGeometry.CenteredCurveChart a x), self.chart.target = Metric.ball 0 self.radius

ComplexGeometry.CompactTransporterFinite : {G : Type uG} → [inst : Group G] → {X : Type uB} → [TopologicalSpace X] → [MulAction G X] → Prop

ComplexGeometry.CompactifiedTriangleQuotient : (G : Type uG) → [inst : Group G] → [MulAction G UpperHalfPlane] → Type

ComplexGeometry.CompletedPullback : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            ComplexGeometry.Atlas ℂ X →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) → ComplexGeometry.CurveBranchedCover b c → (X → Z) → Type (max uX uY uX)

ComplexGeometry.ComplexStructure : {V : Type uV} → [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → Type (max 0 uV)

ComplexGeometry.ConstantAffineAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B →
            (V : Type uV) →
              [inst : NormedAddCommGroup V] →
                [NormedSpace ℝ V] → (G : Type uG) → [inst : Group G] → [MulAction G B] → Type (max uG uV)

ComplexGeometry.ConstantAffineAction.action : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → MulAction G (B × V)

ComplexGeometry.ConstantAffineAction.action_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G) (g : G) (b : B) (x : V),
  g • (b, x) = (g • b, (D.linear g) x + D.shift g)

ComplexGeometry.ConstantAffineAction.baseHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G → B ≃ₜ B

ComplexGeometry.ConstantAffineAction.base_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G) (g : G),
  ComplexGeometry.Bihol a.charts a.charts (D.baseHomeomorph g)

ComplexGeometry.ConstantAffineAction.base_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (self : ComplexGeometry.ConstantAffineAction a V G) (g : G),
  ComplexGeometry.Hol a.charts a.charts fun b => g • b

ComplexGeometry.ConstantAffineAction.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              {inst_3 : NormedAddCommGroup V} →
                {inst_4 : NormedSpace ℝ V} →
                  {G : Type uG} →
                    {inst_5 : Group G} → {inst_6 : MulAction G B} → ComplexGeometry.ConstantAffineAction a V G → ℕ

ComplexGeometry.ConstantAffineAction.linear : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G →* V ≃L[ℝ] V

ComplexGeometry.ConstantAffineAction.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (linear : G →* V ≃L[ℝ] V) →
                          (shift : G → V) →
                            (∀ (g h : G), shift (g * h) = (linear g) (shift h) + shift g) →
                              (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
                                ComplexGeometry.ConstantAffineAction a V G

ComplexGeometry.ConstantAffineAction.noConfusionType : Sort u →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {a : ComplexGeometry.Atlas E B} →
              {V : Type uV} →
                [inst_3 : NormedAddCommGroup V] →
                  [inst_4 : NormedSpace ℝ V] →
                    {G : Type uG} →
                      [inst_5 : Group G] →
                        [inst_6 : MulAction G B] →
                          ComplexGeometry.ConstantAffineAction a V G →
                            {B' : Type uB} →
                              [inst' : TopologicalSpace B'] →
                                {E' : Type uE} →
                                  [inst'_1 : NormedAddCommGroup E'] →
                                    [inst'_2 : NormedSpace ℂ E'] →
                                      {a' : ComplexGeometry.Atlas E' B'} →
                                        {V' : Type uV} →
                                          [inst'_3 : NormedAddCommGroup V'] →
                                            [inst'_4 : NormedSpace ℝ V'] →
                                              {G' : Type uG} →
                                                [inst'_5 : Group G'] →
                                                  [inst'_6 : MulAction G' B'] →
                                                    ComplexGeometry.ConstantAffineAction a' V' G' → Sort u

ComplexGeometry.ConstantAffineAction.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {motive : ComplexGeometry.ConstantAffineAction a V G → Sort u} →
                          ((linear : G →* V ≃L[ℝ] V) →
                              (shift : G → V) →
                                (shift_mul : ∀ (g h : G), shift (g * h) = (linear g) (shift h) + shift g) →
                                  (base_holomorphic : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
                                    motive
                                      { linear := linear, shift := shift, shift_mul := shift_mul,
                                        base_holomorphic := base_holomorphic }) →
                            (t : ComplexGeometry.ConstantAffineAction a V G) → motive t

ComplexGeometry.ConstantAffineAction.shift : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] → [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G → V

ComplexGeometry.ConstantAffineAction.shift_inv : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G) (g : G),
  D.shift g⁻¹ = -(D.linear g).symm (D.shift g)

ComplexGeometry.ConstantAffineAction.shift_mul : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (self : ComplexGeometry.ConstantAffineAction a V G) (g h : G),
  self.shift (g * h) = (self.linear g) (self.shift h) + self.shift g

ComplexGeometry.ConstantAffineAction.shift_one : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G), D.shift 1 = 0

ComplexGeometry.ConstantAffineQuotient : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → Type (max uB uV)

ComplexGeometry.Covariant : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type v} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type w} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type uW} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type uF} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop

ComplexGeometry.CurveBranchedCover : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → Type (max (max (uI + 1) uY) uZ)

ComplexGeometry.CurveBranchedCover.branchDisc : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            (self : ComplexGeometry.CurveBranchedCover b c) →
              (z : Z) → z ∈ self.branchValues → ComplexGeometry.BranchDisc b c self.map z

ComplexGeometry.CurveBranchedCover.branchValues : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Set Z

ComplexGeometry.CurveBranchedCover.closed : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} (self : ComplexGeometry.CurveBranchedCover b c), IsClosed self.branchValues

ComplexGeometry.CurveBranchedCover.covering : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} (self : ComplexGeometry.CurveBranchedCover b c),
  IsCoveringMap fun y => ⟨self.map ↑y, ⋯⟩

ComplexGeometry.CurveBranchedCover.ctorIdx : {Y : Type uY} →
  {inst : TopologicalSpace Y} →
    {Z : Type uZ} →
      {inst_1 : TopologicalSpace Z} →
        {b : ComplexGeometry.Atlas ℂ Y} → {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → ℕ

ComplexGeometry.CurveBranchedCover.discrete : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} (self : ComplexGeometry.CurveBranchedCover b c), DiscreteTopology ↑self.branchValues

ComplexGeometry.CurveBranchedCover.holomorphic : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} (self : ComplexGeometry.CurveBranchedCover b c),
  ComplexGeometry.Hol b.charts c.charts self.map

ComplexGeometry.CurveBranchedCover.map : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} → ComplexGeometry.CurveBranchedCover b c → Y → Z

ComplexGeometry.CurveBranchedCover.mk : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            (map : Y → Z) →
              ComplexGeometry.Hol b.charts c.charts map →
                Function.Surjective map →
                  (branchValues : Set Z) →
                    IsClosed branchValues →
                      DiscreteTopology ↑branchValues →
                        (IsCoveringMap fun y => ⟨map ↑y, ⋯⟩) →
                          ((z : Z) → z ∈ branchValues → ComplexGeometry.BranchDisc b c map z) →
                            ComplexGeometry.CurveBranchedCover b c

ComplexGeometry.CurveBranchedCover.noConfusionType : Sort u →
  {Y : Type uY} →
    [inst : TopologicalSpace Y] →
      {Z : Type uZ} →
        [inst_1 : TopologicalSpace Z] →
          {b : ComplexGeometry.Atlas ℂ Y} →
            {c : ComplexGeometry.Atlas ℂ Z} →
              ComplexGeometry.CurveBranchedCover b c →
                {Y' : Type uY} →
                  [inst' : TopologicalSpace Y'] →
                    {Z' : Type uZ} →
                      [inst'_1 : TopologicalSpace Z'] →
                        {b' : ComplexGeometry.Atlas ℂ Y'} →
                          {c' : ComplexGeometry.Atlas ℂ Z'} → ComplexGeometry.CurveBranchedCover b' c' → Sort u

ComplexGeometry.CurveBranchedCover.rec : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        {b : ComplexGeometry.Atlas ℂ Y} →
          {c : ComplexGeometry.Atlas ℂ Z} →
            {motive : ComplexGeometry.CurveBranchedCover b c → Sort u} →
              ((map : Y → Z) →
                  (holomorphic : ComplexGeometry.Hol b.charts c.charts map) →
                    (surjective : Function.Surjective map) →
                      (branchValues : Set Z) →
                        (closed : IsClosed branchValues) →
                          (discrete : DiscreteTopology ↑branchValues) →
                            (covering : IsCoveringMap fun y => ⟨map ↑y, ⋯⟩) →
                              (branchDisc : (z : Z) → z ∈ branchValues → ComplexGeometry.BranchDisc b c map z) →
                                motive
                                  { map := map, holomorphic := holomorphic, surjective := surjective,
                                    branchValues := branchValues, closed := closed, discrete := discrete,
                                    covering := covering, branchDisc := branchDisc }) →
                (t : ComplexGeometry.CurveBranchedCover b c) → motive t

ComplexGeometry.CurveBranchedCover.surjective : ∀ {Y : Type uY} [inst : TopologicalSpace Y] {Z : Type uZ} [inst_1 : TopologicalSpace Z] {b : ComplexGeometry.Atlas ℂ Y}
  {c : ComplexGeometry.Atlas ℂ Z} (self : ComplexGeometry.CurveBranchedCover b c), Function.Surjective self.map

ComplexGeometry.CurveMeromorphic : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → Prop

ComplexGeometry.CurveMeromorphicOn : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → Set X → Prop

ComplexGeometry.DifferentialRatio : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → (X → ℂ) → (X → ℂ) → Prop

ComplexGeometry.DivisorSection : {X : Type uX} →
  [inst : TopologicalSpace X] → {a : ComplexGeometry.Atlas ℂ X} → (X → ℤ) → TopologicalSpace.Opens X → Type uX

ComplexGeometry.DivisorSection.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {D : X → ℤ} → {U : TopologicalSpace.Opens X} → ComplexGeometry.DivisorSection D U → ℕ

ComplexGeometry.DivisorSection.meromorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {D : X → ℤ} {U : TopologicalSpace.Opens X}
  (self : ComplexGeometry.DivisorSection D U), ComplexGeometry.CurveMeromorphicOn a self.value ↑U

ComplexGeometry.DivisorSection.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {D : X → ℤ} →
        {U : TopologicalSpace.Opens X} →
          (value : X → ℂ) →
            ComplexGeometry.CurveMeromorphicOn a value ↑U →
              (∀ x ∉ U, value x = 0) →
                (∀ x ∈ U, 0 ≤ ComplexGeometry.curveMeromorphicOrder a value x + ↑(D x)) →
                  ComplexGeometry.DivisorSection D U

ComplexGeometry.DivisorSection.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {D : X → ℤ} →
          {U : TopologicalSpace.Opens X} →
            ComplexGeometry.DivisorSection D U →
              {X' : Type uX} →
                [inst' : TopologicalSpace X'] →
                  {a' : ComplexGeometry.Atlas ℂ X'} →
                    {D' : X' → ℤ} → {U' : TopologicalSpace.Opens X'} → ComplexGeometry.DivisorSection D' U' → Sort u

ComplexGeometry.DivisorSection.order : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {D : X → ℤ} {U : TopologicalSpace.Opens X}
  (self : ComplexGeometry.DivisorSection D U),
  ∀ x ∈ U, 0 ≤ ComplexGeometry.curveMeromorphicOrder a self.value x + ↑(D x)

ComplexGeometry.DivisorSection.outside : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {D : X → ℤ} {U : TopologicalSpace.Opens X}
  (self : ComplexGeometry.DivisorSection D U), ∀ x ∉ U, self.value x = 0

ComplexGeometry.DivisorSection.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {D : X → ℤ} →
        {U : TopologicalSpace.Opens X} →
          {motive : ComplexGeometry.DivisorSection D U → Sort u} →
            ((value : X → ℂ) →
                (meromorphic : ComplexGeometry.CurveMeromorphicOn a value ↑U) →
                  (outside : ∀ x ∉ U, value x = 0) →
                    (order : ∀ x ∈ U, 0 ≤ ComplexGeometry.curveMeromorphicOrder a value x + ↑(D x)) →
                      motive { value := value, meromorphic := meromorphic, outside := outside, order := order }) →
              (t : ComplexGeometry.DivisorSection D U) → motive t

ComplexGeometry.DivisorSection.value : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {D : X → ℤ} → {U : TopologicalSpace.Opens X} → ComplexGeometry.DivisorSection D U → X → ℂ

ComplexGeometry.EquivariantPlaneMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        ComplexGeometry.FlatLinearData a W G → (r : ℕ) → (B → ComplexGeometry.RankPlane r W) → Prop

ComplexGeometry.EquivariantVectorMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → (B → W) → Prop

ComplexGeometry.ExactLatticeExtension : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              ComplexGeometry.ConstantAffineAction a V T → Submodule ℤ V → Type (max (max uG uT) uV)

ComplexGeometry.ExactLatticeExtension.base : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ) (g : T) (b : B), g • b = self.project g • b

ComplexGeometry.ExactLatticeExtension.base_kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ) (g : T), (∀ (b : B), g • b = b) ↔ g ∈ self.translations.range

ComplexGeometry.ExactLatticeExtension.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {V : Type uV} →
            {inst_3 : NormedAddCommGroup V} →
              {inst_4 : NormedSpace ℝ V} →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    {inst_5 : Group G} →
                      {inst_6 : MulAction G B} →
                        {T : Type uT} →
                          {inst_7 : Group T} →
                            {inst_8 : MulAction T B} →
                              {D : ComplexGeometry.ConstantAffineAction a V T} →
                                {Λ : Submodule ℤ V} → ComplexGeometry.ExactLatticeExtension D Λ → ℕ

ComplexGeometry.ExactLatticeExtension.injective : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ), Function.Injective ⇑self.translations

ComplexGeometry.ExactLatticeExtension.kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ), self.project.ker = self.translations.range

ComplexGeometry.ExactLatticeExtension.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              {D : ComplexGeometry.ConstantAffineAction a V T} →
                                {Λ : Submodule ℤ V} →
                                  (project : T →* G) →
                                    Function.Surjective ⇑project →
                                      (translations : Multiplicative ↥Λ →* T) →
                                        Function.Injective ⇑translations →
                                          project.ker = translations.range →
                                            (∀ (g : T) (b : B), g • b = project g • b) →
                                              (∀ (g : T), (∀ (b : B), g • b = b) ↔ g ∈ translations.range) →
                                                (∀ (v : ↥Λ),
                                                    D.linear (translations (Multiplicative.ofAdd v)) =
                                                      ContinuousLinearEquiv.refl ℝ V) →
                                                  (∀ (v : ↥Λ), D.shift (translations (Multiplicative.ofAdd v)) = ↑v) →
                                                    ComplexGeometry.ExactLatticeExtension D Λ

ComplexGeometry.ExactLatticeExtension.noConfusionType : Sort u →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {a : ComplexGeometry.Atlas E B} →
                    {G : Type uG} →
                      [inst_5 : Group G] →
                        [inst_6 : MulAction G B] →
                          {T : Type uT} →
                            [inst_7 : Group T] →
                              [inst_8 : MulAction T B] →
                                {D : ComplexGeometry.ConstantAffineAction a V T} →
                                  {Λ : Submodule ℤ V} →
                                    ComplexGeometry.ExactLatticeExtension D Λ →
                                      {B' : Type uB} →
                                        [inst' : TopologicalSpace B'] →
                                          {E' : Type uE} →
                                            [inst'_1 : NormedAddCommGroup E'] →
                                              [inst'_2 : NormedSpace ℂ E'] →
                                                {V' : Type uV} →
                                                  [inst'_3 : NormedAddCommGroup V'] →
                                                    [inst'_4 : NormedSpace ℝ V'] →
                                                      {a' : ComplexGeometry.Atlas E' B'} →
                                                        {G' : Type uG} →
                                                          [inst'_5 : Group G'] →
                                                            [inst'_6 : MulAction G' B'] →
                                                              {T' : Type uT} →
                                                                [inst'_7 : Group T'] →
                                                                  [inst'_8 : MulAction T' B'] →
                                                                    {D' :
                                                                        ComplexGeometry.ConstantAffineAction a' V' T'} →
                                                                      {Λ' : Submodule ℤ V'} →
                                                                        ComplexGeometry.ExactLatticeExtension D' Λ' →
                                                                          Sort u

ComplexGeometry.ExactLatticeExtension.project : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              {D : ComplexGeometry.ConstantAffineAction a V T} →
                                {Λ : Submodule ℤ V} → ComplexGeometry.ExactLatticeExtension D Λ → T →* G

ComplexGeometry.ExactLatticeExtension.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              {D : ComplexGeometry.ConstantAffineAction a V T} →
                                {Λ : Submodule ℤ V} →
                                  {motive : ComplexGeometry.ExactLatticeExtension D Λ → Sort u} →
                                    ((project : T →* G) →
                                        (surjective : Function.Surjective ⇑project) →
                                          (translations : Multiplicative ↥Λ →* T) →
                                            (injective : Function.Injective ⇑translations) →
                                              (kernel : project.ker = translations.range) →
                                                (base : ∀ (g : T) (b : B), g • b = project g • b) →
                                                  (base_kernel :
                                                      ∀ (g : T), (∀ (b : B), g • b = b) ↔ g ∈ translations.range) →
                                                    (translation_linear :
                                                        ∀ (v : ↥Λ),
                                                          D.linear (translations (Multiplicative.ofAdd v)) =
                                                            ContinuousLinearEquiv.refl ℝ V) →
                                                      (translation_shift :
                                                          ∀ (v : ↥Λ),
                                                            D.shift (translations (Multiplicative.ofAdd v)) = ↑v) →
                                                        motive
                                                          { project := project, surjective := surjective,
                                                            translations := translations, injective := injective,
                                                            kernel := kernel, base := base, base_kernel := base_kernel,
                                                            translation_linear := translation_linear,
                                                            translation_shift := translation_shift }) →
                                      (t : ComplexGeometry.ExactLatticeExtension D Λ) → motive t

ComplexGeometry.ExactLatticeExtension.surjective : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ), Function.Surjective ⇑self.project

ComplexGeometry.ExactLatticeExtension.translation_linear : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ) (v : ↥Λ),
  D.linear (self.translations (Multiplicative.ofAdd v)) = ContinuousLinearEquiv.refl ℝ V

ComplexGeometry.ExactLatticeExtension.translation_shift : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] {T : Type uT} [inst_7 : Group T] [inst_8 : MulAction T B]
  {D : ComplexGeometry.ConstantAffineAction a V T} {Λ : Submodule ℤ V}
  (self : ComplexGeometry.ExactLatticeExtension D Λ) (v : ↥Λ), D.shift (self.translations (Multiplicative.ofAdd v)) = ↑v

ComplexGeometry.ExactLatticeExtension.translations : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              {D : ComplexGeometry.ConstantAffineAction a V T} →
                                {Λ : Submodule ℤ V} → ComplexGeometry.ExactLatticeExtension D Λ → Multiplicative ↥Λ →* T

ComplexGeometry.ExtensionFibre : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      ComplexGeometry.ExactLatticeExtension D Λ → B → Type (max 0 uB uV)

ComplexGeometry.FlatAssociated : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → Type (max uB uW)

ComplexGeometry.FlatGrassmannAssociated : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → ℕ → Type (max uB uW)

ComplexGeometry.FlatHolomorphicPlaneSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → ℕ → Type (max 0 uB uW)

ComplexGeometry.FlatHolomorphicSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                [FiniteDimensional ℂ E] →
                  {W : Type uW} →
                    [inst_7 : NormedAddCommGroup W] →
                      [inst_8 : NormedSpace ℂ W] →
                        [FiniteDimensional ℂ W] →
                          {a : ComplexGeometry.Atlas E B} →
                            {G : Type uG} →
                              [inst_10 : Group G] →
                                [inst_11 : MulAction G B] →
                                  [ContinuousConstSMul G B] →
                                    [baseFree : IsCancelSMul G B] →
                                      [baseProper : ProperlyDiscontinuousSMul G B] →
                                        ComplexGeometry.FlatLinearData a W G → Type (max 0 uB uW)

ComplexGeometry.FlatLinearData : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B →
            (W : Type uW) →
              [inst : NormedAddCommGroup W] →
                [NormedSpace ℂ W] → (G : Type uG) → [inst : Group G] → [MulAction G B] → Type (max uG uW)

ComplexGeometry.FlatLinearData.action : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → MulAction G (B × W)

ComplexGeometry.FlatLinearData.base_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (self : ComplexGeometry.FlatLinearData a W G) (g : G),
  ComplexGeometry.Hol a.charts a.charts fun b => g • b

ComplexGeometry.FlatLinearData.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              {inst_3 : NormedAddCommGroup W} →
                {inst_4 : NormedSpace ℂ W} →
                  {G : Type uG} →
                    {inst_5 : Group G} → {inst_6 : MulAction G B} → ComplexGeometry.FlatLinearData a W G → ℕ

ComplexGeometry.FlatLinearData.linear : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → G →* W ≃L[ℂ] W

ComplexGeometry.FlatLinearData.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (G →* W ≃L[ℂ] W) →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
                            ComplexGeometry.FlatLinearData a W G

ComplexGeometry.FlatLinearData.noConfusionType : Sort u →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {a : ComplexGeometry.Atlas E B} →
              {W : Type uW} →
                [inst_3 : NormedAddCommGroup W] →
                  [inst_4 : NormedSpace ℂ W] →
                    {G : Type uG} →
                      [inst_5 : Group G] →
                        [inst_6 : MulAction G B] →
                          ComplexGeometry.FlatLinearData a W G →
                            {B' : Type uB} →
                              [inst' : TopologicalSpace B'] →
                                {E' : Type uE} →
                                  [inst'_1 : NormedAddCommGroup E'] →
                                    [inst'_2 : NormedSpace ℂ E'] →
                                      {a' : ComplexGeometry.Atlas E' B'} →
                                        {W' : Type uW} →
                                          [inst'_3 : NormedAddCommGroup W'] →
                                            [inst'_4 : NormedSpace ℂ W'] →
                                              {G' : Type uG} →
                                                [inst'_5 : Group G'] →
                                                  [inst'_6 : MulAction G' B'] →
                                                    ComplexGeometry.FlatLinearData a' W' G' → Sort u

ComplexGeometry.FlatLinearData.planeAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        ComplexGeometry.FlatLinearData a W G → (r : ℕ) → MulAction G (B × ComplexGeometry.RankPlane r W)

ComplexGeometry.FlatLinearData.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {motive : ComplexGeometry.FlatLinearData a W G → Sort u} →
                          ((linear : G →* W ≃L[ℂ] W) →
                              (base_holomorphic : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
                                motive { linear := linear, base_holomorphic := base_holomorphic }) →
                            (t : ComplexGeometry.FlatLinearData a W G) → motive t

ComplexGeometry.GraphComplex : ℕ → Type

ComplexGeometry.GraphReal : ℕ → Type

ComplexGeometry.HasHermitianInertia : {W : Type uW} → [inst : AddCommGroup W] → [_root_.Module ℂ W] → (W → W → ℂ) → ℕ → ℕ → Prop

ComplexGeometry.HasInertia : {V : Type uV} → [inst : AddCommGroup V] → [_root_.Module ℝ V] → (V → ℝ) → ℕ → ℕ → Prop

ComplexGeometry.Hol : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop

ComplexGeometry.HolOn : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop

ComplexGeometry.HolomorphicAffineSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {B' : Type u} →
            [inst_3 : TopologicalSpace B'] →
              {E' : Type v} →
                [inst_4 : NormedAddCommGroup E'] →
                  [inst_5 : NormedSpace ℂ E'] →
                    {V' : Type w} →
                      [inst_6 : NormedAddCommGroup V'] →
                        [inst_7 : NormedSpace ℝ V'] →
                          {W' : Type uW} →
                            [inst_8 : NormedAddCommGroup W'] →
                              [inst_9 : NormedSpace ℂ W'] →
                                {F' : Type uF} →
                                  [inst_10 : NormedAddCommGroup F'] →
                                    [inst_11 : NormedSpace ℂ F'] →
                                      {a : ComplexGeometry.Atlas E B} →
                                        {a' : ComplexGeometry.Atlas E' B'} →
                                          {R' : ComplexGeometry.RealForm V' W'} →
                                            ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                              (B → B') → (B → V') → Prop

ComplexGeometry.HolomorphicPeriodFamily : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type uF) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max uB uW)

ComplexGeometry.HolomorphicPeriodFamily.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {V : Type uV} →
            {inst_3 : NormedAddCommGroup V} →
              {inst_4 : NormedSpace ℝ V} →
                {W : Type uW} →
                  {inst_5 : NormedAddCommGroup W} →
                    {inst_6 : NormedSpace ℂ W} →
                      {F : Type uF} →
                        {inst_7 : NormedAddCommGroup F} →
                          {inst_8 : NormedSpace ℂ F} →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} → ComplexGeometry.HolomorphicPeriodFamily F a R → ℕ

ComplexGeometry.HolomorphicPeriodFamily.localQuotient : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (self : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B),
  ∃ U,
    b ∈ U ∧
      ∃ L,
        ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
          ∀ z ∈ U, Function.Surjective ⇑(L z) ∧ (↑(L z)).ker = self.plane z

ComplexGeometry.HolomorphicPeriodFamily.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (plane : B → Submodule ℂ W) →
                                  (∀ (b : B), IsCompl (plane b) (ComplexGeometry.conjugate R (plane b))) →
                                    (∀ (b : B), Module.finrank ℂ ↥(plane b) = Module.finrank ℂ F) →
                                      (∀ (b : B),
                                          ∃ U,
                                            b ∈ U ∧
                                              ∃ L,
                                                ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
                                                  ∀ z ∈ U, Function.Surjective ⇑(L z) ∧ (↑(L z)).ker = plane z) →
                                        ComplexGeometry.HolomorphicPeriodFamily F a R

ComplexGeometry.HolomorphicPeriodFamily.noConfusionType : Sort u →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        {F : Type uF} →
                          [inst_7 : NormedAddCommGroup F] →
                            [inst_8 : NormedSpace ℂ F] →
                              {a : ComplexGeometry.Atlas E B} →
                                {R : ComplexGeometry.RealForm V W} →
                                  ComplexGeometry.HolomorphicPeriodFamily F a R →
                                    {B' : Type uB} →
                                      [inst' : TopologicalSpace B'] →
                                        {E' : Type uE} →
                                          [inst'_1 : NormedAddCommGroup E'] →
                                            [inst'_2 : NormedSpace ℂ E'] →
                                              {V' : Type uV} →
                                                [inst'_3 : NormedAddCommGroup V'] →
                                                  [inst'_4 : NormedSpace ℝ V'] →
                                                    {W' : Type uW} →
                                                      [inst'_5 : NormedAddCommGroup W'] →
                                                        [inst'_6 : NormedSpace ℂ W'] →
                                                          {F' : Type uF} →
                                                            [inst'_7 : NormedAddCommGroup F'] →
                                                              [inst'_8 : NormedSpace ℂ F'] →
                                                                {a' : ComplexGeometry.Atlas E' B'} →
                                                                  {R' : ComplexGeometry.RealForm V' W'} →
                                                                    ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                      Sort u

ComplexGeometry.HolomorphicPeriodFamily.pair : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_7 : NormedAddCommGroup W] →
                        [inst_8 : NormedSpace ℂ W] →
                          [FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_10 : NormedAddCommGroup F] →
                                [inst_11 : NormedSpace ℂ F] →
                                  [FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        ComplexGeometry.HolomorphicPeriodFamily F a R →
                                          ComplexGeometry.HolomorphicPeriodFamily (F × F) a R.pair

ComplexGeometry.HolomorphicPeriodFamily.pair_plane : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B), P.pair.plane b = (P.plane b).prod (P.plane b)

ComplexGeometry.HolomorphicPeriodFamily.plane : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → B → Submodule ℂ W

ComplexGeometry.HolomorphicPeriodFamily.rank : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (self : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B), Module.finrank ℂ ↥(self.plane b) = Module.finrank ℂ F

ComplexGeometry.HolomorphicPeriodFamily.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {motive : ComplexGeometry.HolomorphicPeriodFamily F a R → Sort u} →
                                  ((plane : B → Submodule ℂ W) →
                                      (transverse :
                                          ∀ (b : B), IsCompl (plane b) (ComplexGeometry.conjugate R (plane b))) →
                                        (rank : ∀ (b : B), Module.finrank ℂ ↥(plane b) = Module.finrank ℂ F) →
                                          (localQuotient :
                                              ∀ (b : B),
                                                ∃ U,
                                                  b ∈ U ∧
                                                    ∃ L,
                                                      ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
                                                        ∀ z ∈ U, Function.Surjective ⇑(L z) ∧ (↑(L z)).ker = plane z) →
                                            motive
                                              { plane := plane, transverse := transverse, rank := rank,
                                                localQuotient := localQuotient }) →
                                    (t : ComplexGeometry.HolomorphicPeriodFamily F a R) → motive t

ComplexGeometry.HolomorphicPeriodFamily.transverse : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (self : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B),
  IsCompl (self.plane b) (ComplexGeometry.conjugate R (self.plane b))

ComplexGeometry.HolomorphicPlaneMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                ComplexGeometry.Atlas E B → (r : ℕ) → (B → ComplexGeometry.RankPlane r W) → Prop

ComplexGeometry.LiftGerm : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            ComplexGeometry.Atlas ℂ X →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  ComplexGeometry.CurveBranchedCover b c → (X → Z) → X → Type (max 0 uX uY)

ComplexGeometry.LineIso : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {κ : Type uJ} →
          ComplexGeometry.LineTransition a ι → ComplexGeometry.LineTransition a κ → Type (max (max uI uJ) uX)

ComplexGeometry.LineIso.coefficient : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {κ : Type uJ} →
          {L : ComplexGeometry.LineTransition a ι} →
            {M : ComplexGeometry.LineTransition a κ} → ComplexGeometry.LineIso L M → κ → ι → X → ℂ

ComplexGeometry.LineIso.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {κ : Type uJ} →
          {L : ComplexGeometry.LineTransition a ι} →
            {M : ComplexGeometry.LineTransition a κ} → ComplexGeometry.LineIso L M → ℕ

ComplexGeometry.LineIso.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} {κ : Type uJ}
  {L : ComplexGeometry.LineTransition a ι} {M : ComplexGeometry.LineTransition a κ} (self : ComplexGeometry.LineIso L M)
  (i : κ) (j : ι),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.coefficient i j) (↑(M.domain i) ∩ ↑(L.domain j))

ComplexGeometry.LineIso.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {κ : Type uJ} →
          {L : ComplexGeometry.LineTransition a ι} →
            {M : ComplexGeometry.LineTransition a κ} →
              (coefficient : κ → ι → X → ℂ) →
                (∀ (i : κ) (j : ι),
                    ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i j)
                      (↑(M.domain i) ∩ ↑(L.domain j))) →
                  (∀ (i : κ) (j : ι), ∀ x ∈ M.domain i, x ∈ L.domain j → coefficient i j x ≠ 0) →
                    (∀ (i h : κ) (j k : ι),
                        ∀ x ∈ M.domain i,
                          x ∈ M.domain h →
                            x ∈ L.domain j →
                              x ∈ L.domain k →
                                coefficient i j x * L.change j k x = M.change i h x * coefficient h k x) →
                      ComplexGeometry.LineIso L M

ComplexGeometry.LineIso.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {κ : Type uJ} →
            {L : ComplexGeometry.LineTransition a ι} →
              {M : ComplexGeometry.LineTransition a κ} →
                ComplexGeometry.LineIso L M →
                  {X' : Type uX} →
                    [inst' : TopologicalSpace X'] →
                      {a' : ComplexGeometry.Atlas ℂ X'} →
                        {ι' : Type uI} →
                          {κ' : Type uJ} →
                            {L' : ComplexGeometry.LineTransition a' ι'} →
                              {M' : ComplexGeometry.LineTransition a' κ'} → ComplexGeometry.LineIso L' M' → Sort u

ComplexGeometry.LineIso.nonzero : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} {κ : Type uJ}
  {L : ComplexGeometry.LineTransition a ι} {M : ComplexGeometry.LineTransition a κ} (self : ComplexGeometry.LineIso L M)
  (i : κ) (j : ι), ∀ x ∈ M.domain i, x ∈ L.domain j → self.coefficient i j x ≠ 0

ComplexGeometry.LineIso.overlap : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} {κ : Type uJ}
  {L : ComplexGeometry.LineTransition a ι} {M : ComplexGeometry.LineTransition a κ} (self : ComplexGeometry.LineIso L M)
  (i h : κ) (j k : ι),
  ∀ x ∈ M.domain i,
    x ∈ M.domain h →
      x ∈ L.domain j →
        x ∈ L.domain k → self.coefficient i j x * L.change j k x = M.change i h x * self.coefficient h k x

ComplexGeometry.LineIso.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {κ : Type uJ} →
          {L : ComplexGeometry.LineTransition a ι} →
            {M : ComplexGeometry.LineTransition a κ} →
              {motive : ComplexGeometry.LineIso L M → Sort u} →
                ((coefficient : κ → ι → X → ℂ) →
                    (holomorphic :
                        ∀ (i : κ) (j : ι),
                          ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i j)
                            (↑(M.domain i) ∩ ↑(L.domain j))) →
                      (nonzero : ∀ (i : κ) (j : ι), ∀ x ∈ M.domain i, x ∈ L.domain j → coefficient i j x ≠ 0) →
                        (overlap :
                            ∀ (i h : κ) (j k : ι),
                              ∀ x ∈ M.domain i,
                                x ∈ M.domain h →
                                  x ∈ L.domain j →
                                    x ∈ L.domain k →
                                      coefficient i j x * L.change j k x = M.change i h x * coefficient h k x) →
                          motive
                            { coefficient := coefficient, holomorphic := holomorphic, nonzero := nonzero,
                              overlap := overlap }) →
                  (t : ComplexGeometry.LineIso L M) → motive t

ComplexGeometry.LineSection : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → Type (max uI uX)

ComplexGeometry.LineSection.coefficient : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.LineSection L → ι → X → ℂ

ComplexGeometry.LineSection.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.LineSection L → ℕ

ComplexGeometry.LineSection.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.LineSection L) (i : ι),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.coefficient i) ↑(L.domain i)

ComplexGeometry.LineSection.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          (coefficient : ι → X → ℂ) →
            (∀ (i : ι), ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i) ↑(L.domain i)) →
              (∀ (i : ι), ∀ x ∉ L.domain i, coefficient i x = 0) →
                (∀ (i j : ι), ∀ x ∈ L.domain i, x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x) →
                  ComplexGeometry.LineSection L

ComplexGeometry.LineSection.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {L : ComplexGeometry.LineTransition a ι} →
            ComplexGeometry.LineSection L →
              {X' : Type uX} →
                [inst' : TopologicalSpace X'] →
                  {a' : ComplexGeometry.Atlas ℂ X'} →
                    {ι' : Type uI} →
                      {L' : ComplexGeometry.LineTransition a' ι'} → ComplexGeometry.LineSection L' → Sort u

ComplexGeometry.LineSection.outside : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.LineSection L) (i : ι),
  ∀ x ∉ L.domain i, self.coefficient i x = 0

ComplexGeometry.LineSection.overlap : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.LineSection L) (i j : ι),
  ∀ x ∈ L.domain i, x ∈ L.domain j → self.coefficient i x = L.change i j x * self.coefficient j x

ComplexGeometry.LineSection.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {motive : ComplexGeometry.LineSection L → Sort u} →
            ((coefficient : ι → X → ℂ) →
                (holomorphic :
                    ∀ (i : ι),
                      ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i) ↑(L.domain i)) →
                  (outside : ∀ (i : ι), ∀ x ∉ L.domain i, coefficient i x = 0) →
                    (overlap :
                        ∀ (i j : ι),
                          ∀ x ∈ L.domain i, x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x) →
                      motive
                        { coefficient := coefficient, holomorphic := holomorphic, outside := outside,
                          overlap := overlap }) →
              (t : ComplexGeometry.LineSection L) → motive t

ComplexGeometry.LineSectionOn : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → ComplexGeometry.LineTransition a ι → TopologicalSpace.Opens X → Type (max uI uX)

ComplexGeometry.LineSectionOn.coefficient : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {U : TopologicalSpace.Opens X} → ComplexGeometry.LineSectionOn L U → ι → X → ℂ

ComplexGeometry.LineSectionOn.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {U : TopologicalSpace.Opens X} → ComplexGeometry.LineSectionOn L U → ℕ

ComplexGeometry.LineSectionOn.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {U : TopologicalSpace.Opens X} (self : ComplexGeometry.LineSectionOn L U)
  (i : ι), ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.coefficient i) (↑(L.domain i) ∩ ↑U)

ComplexGeometry.LineSectionOn.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {U : TopologicalSpace.Opens X} →
            (coefficient : ι → X → ℂ) →
              (∀ (i : ι),
                  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i) (↑(L.domain i) ∩ ↑U)) →
                (∀ (i : ι), ∀ x ∉ ↑(L.domain i) ∩ ↑U, coefficient i x = 0) →
                  (∀ (i j : ι),
                      ∀ x ∈ L.domain i, x ∈ L.domain j → x ∈ U → coefficient i x = L.change i j x * coefficient j x) →
                    ComplexGeometry.LineSectionOn L U

ComplexGeometry.LineSectionOn.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {L : ComplexGeometry.LineTransition a ι} →
            {U : TopologicalSpace.Opens X} →
              ComplexGeometry.LineSectionOn L U →
                {X' : Type uX} →
                  [inst' : TopologicalSpace X'] →
                    {a' : ComplexGeometry.Atlas ℂ X'} →
                      {ι' : Type uI} →
                        {L' : ComplexGeometry.LineTransition a' ι'} →
                          {U' : TopologicalSpace.Opens X'} → ComplexGeometry.LineSectionOn L' U' → Sort u

ComplexGeometry.LineSectionOn.outside : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {U : TopologicalSpace.Opens X} (self : ComplexGeometry.LineSectionOn L U)
  (i : ι), ∀ x ∉ ↑(L.domain i) ∩ ↑U, self.coefficient i x = 0

ComplexGeometry.LineSectionOn.overlap : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {U : TopologicalSpace.Opens X} (self : ComplexGeometry.LineSectionOn L U)
  (i j : ι), ∀ x ∈ L.domain i, x ∈ L.domain j → x ∈ U → self.coefficient i x = L.change i j x * self.coefficient j x

ComplexGeometry.LineSectionOn.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {U : TopologicalSpace.Opens X} →
            {motive : ComplexGeometry.LineSectionOn L U → Sort u} →
              ((coefficient : ι → X → ℂ) →
                  (holomorphic :
                      ∀ (i : ι),
                        ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i)
                          (↑(L.domain i) ∩ ↑U)) →
                    (outside : ∀ (i : ι), ∀ x ∉ ↑(L.domain i) ∩ ↑U, coefficient i x = 0) →
                      (overlap :
                          ∀ (i j : ι),
                            ∀ x ∈ L.domain i,
                              x ∈ L.domain j → x ∈ U → coefficient i x = L.change i j x * coefficient j x) →
                        motive
                          { coefficient := coefficient, holomorphic := holomorphic, outside := outside,
                            overlap := overlap }) →
                (t : ComplexGeometry.LineSectionOn L U) → motive t

ComplexGeometry.LineTransition : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → Type uI → Type (max uI uX)

ComplexGeometry.LineTransition.change : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → ι → ι → X → ℂ

ComplexGeometry.LineTransition.cocycle : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  (self : ComplexGeometry.LineTransition a ι) (i j k : ι),
  ∀ x ∈ self.domain i, x ∈ self.domain j → x ∈ self.domain k → self.change i j x * self.change j k x = self.change i k x

ComplexGeometry.LineTransition.cover : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  (self : ComplexGeometry.LineTransition a ι) (x : X), ∃ i, x ∈ self.domain i

ComplexGeometry.LineTransition.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} → {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → ℕ

ComplexGeometry.LineTransition.domain : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → ι → TopologicalSpace.Opens X

ComplexGeometry.LineTransition.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  (self : ComplexGeometry.LineTransition a ι) (i j : ι),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.change i j) (↑(self.domain i) ∩ ↑(self.domain j))

ComplexGeometry.LineTransition.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        (domain : ι → TopologicalSpace.Opens X) →
          (∀ (x : X), ∃ i, x ∈ domain i) →
            (change : ι → ι → X → ℂ) →
              (∀ (i j : ι),
                  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (change i j)
                    (↑(domain i) ∩ ↑(domain j))) →
                (∀ (i j : ι), ∀ x ∈ domain i, x ∈ domain j → change i j x ≠ 0) →
                  (∀ (i : ι), ∀ x ∈ domain i, change i i x = 1) →
                    (∀ (i j k : ι),
                        ∀ x ∈ domain i, x ∈ domain j → x ∈ domain k → change i j x * change j k x = change i k x) →
                      ComplexGeometry.LineTransition a ι

ComplexGeometry.LineTransition.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          ComplexGeometry.LineTransition a ι →
            {X' : Type uX} →
              [inst' : TopologicalSpace X'] →
                {a' : ComplexGeometry.Atlas ℂ X'} → {ι' : Type uI} → ComplexGeometry.LineTransition a' ι' → Sort u

ComplexGeometry.LineTransition.nonzero : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  (self : ComplexGeometry.LineTransition a ι) (i j : ι), ∀ x ∈ self.domain i, x ∈ self.domain j → self.change i j x ≠ 0

ComplexGeometry.LineTransition.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {motive : ComplexGeometry.LineTransition a ι → Sort u} →
          ((domain : ι → TopologicalSpace.Opens X) →
              (cover : ∀ (x : X), ∃ i, x ∈ domain i) →
                (change : ι → ι → X → ℂ) →
                  (holomorphic :
                      ∀ (i j : ι),
                        ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (change i j)
                          (↑(domain i) ∩ ↑(domain j))) →
                    (nonzero : ∀ (i j : ι), ∀ x ∈ domain i, x ∈ domain j → change i j x ≠ 0) →
                      (self : ∀ (i : ι), ∀ x ∈ domain i, change i i x = 1) →
                        (cocycle :
                            ∀ (i j k : ι),
                              ∀ x ∈ domain i,
                                x ∈ domain j → x ∈ domain k → change i j x * change j k x = change i k x) →
                          motive
                            { domain := domain, cover := cover, change := change, holomorphic := holomorphic,
                              nonzero := nonzero, self := self, cocycle := cocycle }) →
            (t : ComplexGeometry.LineTransition a ι) → motive t

ComplexGeometry.LineTransition.self : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  (self : ComplexGeometry.LineTransition a ι) (i : ι), ∀ x ∈ self.domain i, self.change i i x = 1

ComplexGeometry.LowerHalfPlane : TopologicalSpace.Opens ℂ

ComplexGeometry.MeromorphicLineSection : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} → {ι : Type uI} → ComplexGeometry.LineTransition a ι → Type (max uI uX)

ComplexGeometry.MeromorphicLineSection.coefficient : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.MeromorphicLineSection L → ι → X → ℂ

ComplexGeometry.MeromorphicLineSection.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.MeromorphicLineSection L → ℕ

ComplexGeometry.MeromorphicLineSection.meromorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.MeromorphicLineSection L) (i : ι),
  ComplexGeometry.CurveMeromorphicOn a (self.coefficient i) ↑(L.domain i)

ComplexGeometry.MeromorphicLineSection.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          (coefficient : ι → X → ℂ) →
            (∀ (i : ι), ComplexGeometry.CurveMeromorphicOn a (coefficient i) ↑(L.domain i)) →
              (∀ (i j : ι), ∀ x ∈ L.domain i, x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x) →
                (∃ i, ∃ x ∈ L.domain i, coefficient i x ≠ 0) → ComplexGeometry.MeromorphicLineSection L

ComplexGeometry.MeromorphicLineSection.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {L : ComplexGeometry.LineTransition a ι} →
            ComplexGeometry.MeromorphicLineSection L →
              {X' : Type uX} →
                [inst' : TopologicalSpace X'] →
                  {a' : ComplexGeometry.Atlas ℂ X'} →
                    {ι' : Type uI} →
                      {L' : ComplexGeometry.LineTransition a' ι'} → ComplexGeometry.MeromorphicLineSection L' → Sort u

ComplexGeometry.MeromorphicLineSection.nonzero : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.MeromorphicLineSection L),
  ∃ i, ∃ x ∈ L.domain i, self.coefficient i x ≠ 0

ComplexGeometry.MeromorphicLineSection.overlap : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} (self : ComplexGeometry.MeromorphicLineSection L) (i j : ι),
  ∀ x ∈ L.domain i, x ∈ L.domain j → self.coefficient i x = L.change i j x * self.coefficient j x

ComplexGeometry.MeromorphicLineSection.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {motive : ComplexGeometry.MeromorphicLineSection L → Sort u} →
            ((coefficient : ι → X → ℂ) →
                (meromorphic : ∀ (i : ι), ComplexGeometry.CurveMeromorphicOn a (coefficient i) ↑(L.domain i)) →
                  (overlap :
                      ∀ (i j : ι),
                        ∀ x ∈ L.domain i, x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x) →
                    (nonzero : ∃ i, ∃ x ∈ L.domain i, coefficient i x ≠ 0) →
                      motive
                        { coefficient := coefficient, meromorphic := meromorphic, overlap := overlap,
                          nonzero := nonzero }) →
              (t : ComplexGeometry.MeromorphicLineSection L) → motive t

ComplexGeometry.ModularLowerGroup : Subgroup (↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane)

ComplexGeometry.PolynomialDegreeLE : Polynomial ℂ → ℤ → Prop

ComplexGeometry.PullbackTorus : {B : Type uB} →
  {V : Type uV} → [inst : NormedAddCommGroup V] → {B' : Type u} → (B' → B) → Submodule ℤ V → Type (max u uB uV)

ComplexGeometry.QuotientBundle : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max uW uB)

ComplexGeometry.QuotientFrame : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max (max uB uF) uW)

ComplexGeometry.QuotientFrame.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {V : Type uV} →
            {inst_3 : NormedAddCommGroup V} →
              {inst_4 : NormedSpace ℝ V} →
                {W : Type uW} →
                  {inst_5 : NormedAddCommGroup W} →
                    {inst_6 : NormedSpace ℂ W} →
                      {F : Type uF} →
                        {inst_7 : NormedAddCommGroup F} →
                          {inst_8 : NormedSpace ℂ F} →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → ℕ

ComplexGeometry.QuotientFrame.domain : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → TopologicalSpace.Opens B

ComplexGeometry.QuotientFrame.holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  (self : ComplexGeometry.QuotientFrame P), ComplexGeometry.HolOn a.charts inferInstance self.matrix ↑self.domain

ComplexGeometry.QuotientFrame.kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  (self : ComplexGeometry.QuotientFrame P), ∀ b ∈ self.domain, (↑(self.matrix b)).ker = P.plane b

ComplexGeometry.QuotientFrame.matrix : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  ComplexGeometry.QuotientFrame P → B → W →L[ℂ] F

ComplexGeometry.QuotientFrame.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  (domain : TopologicalSpace.Opens B) →
                                    (matrix : B → W →L[ℂ] F) →
                                      ComplexGeometry.HolOn a.charts inferInstance matrix ↑domain →
                                        (∀ b ∈ domain, Function.Surjective ⇑(matrix b)) →
                                          (∀ b ∈ domain, (↑(matrix b)).ker = P.plane b) →
                                            ComplexGeometry.QuotientFrame P

ComplexGeometry.QuotientFrame.noConfusionType : Sort u →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        {F : Type uF} →
                          [inst_7 : NormedAddCommGroup F] →
                            [inst_8 : NormedSpace ℂ F] →
                              {a : ComplexGeometry.Atlas E B} →
                                {R : ComplexGeometry.RealForm V W} →
                                  {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                    ComplexGeometry.QuotientFrame P →
                                      {B' : Type uB} →
                                        [inst' : TopologicalSpace B'] →
                                          {E' : Type uE} →
                                            [inst'_1 : NormedAddCommGroup E'] →
                                              [inst'_2 : NormedSpace ℂ E'] →
                                                {V' : Type uV} →
                                                  [inst'_3 : NormedAddCommGroup V'] →
                                                    [inst'_4 : NormedSpace ℝ V'] →
                                                      {W' : Type uW} →
                                                        [inst'_5 : NormedAddCommGroup W'] →
                                                          [inst'_6 : NormedSpace ℂ W'] →
                                                            {F' : Type uF} →
                                                              [inst'_7 : NormedAddCommGroup F'] →
                                                                [inst'_8 : NormedSpace ℂ F'] →
                                                                  {a' : ComplexGeometry.Atlas E' B'} →
                                                                    {R' : ComplexGeometry.RealForm V' W'} →
                                                                      {P' :
                                                                          ComplexGeometry.HolomorphicPeriodFamily F' a'
                                                                            R'} →
                                                                        ComplexGeometry.QuotientFrame P' → Sort u

ComplexGeometry.QuotientFrame.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {P : ComplexGeometry.HolomorphicPeriodFamily F a R} →
                                  {motive : ComplexGeometry.QuotientFrame P → Sort u} →
                                    ((domain : TopologicalSpace.Opens B) →
                                        (matrix : B → W →L[ℂ] F) →
                                          (holomorphic : ComplexGeometry.HolOn a.charts inferInstance matrix ↑domain) →
                                            (surjective : ∀ b ∈ domain, Function.Surjective ⇑(matrix b)) →
                                              (kernel : ∀ b ∈ domain, (↑(matrix b)).ker = P.plane b) →
                                                motive
                                                  { domain := domain, matrix := matrix, holomorphic := holomorphic,
                                                    surjective := surjective, kernel := kernel }) →
                                      (t : ComplexGeometry.QuotientFrame P) → motive t

ComplexGeometry.QuotientFrame.surjective : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {P : ComplexGeometry.HolomorphicPeriodFamily F a R}
  (self : ComplexGeometry.QuotientFrame P), ∀ b ∈ self.domain, Function.Surjective ⇑(self.matrix b)

ComplexGeometry.QuotientMatrixInput : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B →
                              ComplexGeometry.RealForm V W → Type (max (max (max (u + 1) uB) uF) uW)

ComplexGeometry.QuotientMatrixInput.Index : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} → ComplexGeometry.QuotientMatrixInput a R → Type u

ComplexGeometry.QuotientMatrixInput.cover : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (self : ComplexGeometry.QuotientMatrixInput a R)
  (b : B), ∃ i, b ∈ self.domain i

ComplexGeometry.QuotientMatrixInput.ctorIdx : {B : Type uB} →
  {inst : TopologicalSpace B} →
    {E : Type uE} →
      {inst_1 : NormedAddCommGroup E} →
        {inst_2 : NormedSpace ℂ E} →
          {V : Type uV} →
            {inst_3 : NormedAddCommGroup V} →
              {inst_4 : NormedSpace ℝ V} →
                {W : Type uW} →
                  {inst_5 : NormedAddCommGroup W} →
                    {inst_6 : NormedSpace ℂ W} →
                      {F : Type uF} →
                        {inst_7 : NormedAddCommGroup F} →
                          {inst_8 : NormedSpace ℂ F} →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} → ComplexGeometry.QuotientMatrixInput a R → ℕ

ComplexGeometry.QuotientMatrixInput.domain : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (self : ComplexGeometry.QuotientMatrixInput a R) → self.Index → TopologicalSpace.Opens B

ComplexGeometry.QuotientMatrixInput.holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (self : ComplexGeometry.QuotientMatrixInput a R)
  (i : self.Index), ComplexGeometry.HolOn a.charts inferInstance (self.matrix i) ↑(self.domain i)

ComplexGeometry.QuotientMatrixInput.matrix : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (self : ComplexGeometry.QuotientMatrixInput a R) → self.Index → B → W →L[ℂ] F

ComplexGeometry.QuotientMatrixInput.mk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (Index : Type u) →
                                  (domain : Index → TopologicalSpace.Opens B) →
                                    (∀ (b : B), ∃ i, b ∈ domain i) →
                                      (matrix : Index → B → W →L[ℂ] F) →
                                        (∀ (i : Index),
                                            ComplexGeometry.HolOn a.charts inferInstance (matrix i) ↑(domain i)) →
                                          (∀ (i : Index),
                                              ∀ b ∈ domain i, Function.Bijective fun v => (matrix i b) (R.embed v)) →
                                            (∀ (i j : Index),
                                                ∀ b ∈ domain i,
                                                  b ∈ domain j → (↑(matrix i b)).ker = (↑(matrix j b)).ker) →
                                              ComplexGeometry.QuotientMatrixInput a R

ComplexGeometry.QuotientMatrixInput.noConfusionType : Sort u_1 →
  {B : Type uB} →
    [inst : TopologicalSpace B] →
      {E : Type uE} →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        {F : Type uF} →
                          [inst_7 : NormedAddCommGroup F] →
                            [inst_8 : NormedSpace ℂ F] →
                              {a : ComplexGeometry.Atlas E B} →
                                {R : ComplexGeometry.RealForm V W} →
                                  ComplexGeometry.QuotientMatrixInput a R →
                                    {B' : Type uB} →
                                      [inst' : TopologicalSpace B'] →
                                        {E' : Type uE} →
                                          [inst'_1 : NormedAddCommGroup E'] →
                                            [inst'_2 : NormedSpace ℂ E'] →
                                              {V' : Type uV} →
                                                [inst'_3 : NormedAddCommGroup V'] →
                                                  [inst'_4 : NormedSpace ℝ V'] →
                                                    {W' : Type uW} →
                                                      [inst'_5 : NormedAddCommGroup W'] →
                                                        [inst'_6 : NormedSpace ℂ W'] →
                                                          {F' : Type uF} →
                                                            [inst'_7 : NormedAddCommGroup F'] →
                                                              [inst'_8 : NormedSpace ℂ F'] →
                                                                {a' : ComplexGeometry.Atlas E' B'} →
                                                                  {R' : ComplexGeometry.RealForm V' W'} →
                                                                    ComplexGeometry.QuotientMatrixInput a' R' → Sort u_1

ComplexGeometry.QuotientMatrixInput.real_bijective : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (self : ComplexGeometry.QuotientMatrixInput a R)
  (i : self.Index), ∀ b ∈ self.domain i, Function.Bijective fun v => (self.matrix i b) (R.embed v)

ComplexGeometry.QuotientMatrixInput.rec : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {motive : ComplexGeometry.QuotientMatrixInput a R → Sort u_1} →
                                  ((Index : Type u) →
                                      (domain : Index → TopologicalSpace.Opens B) →
                                        (cover : ∀ (b : B), ∃ i, b ∈ domain i) →
                                          (matrix : Index → B → W →L[ℂ] F) →
                                            (holomorphic :
                                                ∀ (i : Index),
                                                  ComplexGeometry.HolOn a.charts inferInstance (matrix i) ↑(domain i)) →
                                              (real_bijective :
                                                  ∀ (i : Index),
                                                    ∀ b ∈ domain i,
                                                      Function.Bijective fun v => (matrix i b) (R.embed v)) →
                                                (same_kernel :
                                                    ∀ (i j : Index),
                                                      ∀ b ∈ domain i,
                                                        b ∈ domain j → (↑(matrix i b)).ker = (↑(matrix j b)).ker) →
                                                  motive
                                                    { Index := Index, domain := domain, cover := cover,
                                                      matrix := matrix, holomorphic := holomorphic,
                                                      real_bijective := real_bijective, same_kernel := same_kernel }) →
                                    (t : ComplexGeometry.QuotientMatrixInput a R) → motive t

ComplexGeometry.QuotientMatrixInput.same_kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W]
  [inst_6 : NormedSpace ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (self : ComplexGeometry.QuotientMatrixInput a R)
  (i j : self.Index), ∀ b ∈ self.domain i, b ∈ self.domain j → (↑(self.matrix i b)).ker = (↑(self.matrix j b)).ker

ComplexGeometry.RankPlane : ℕ → (W : Type uW) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max 0 uW)

ComplexGeometry.RealForm : (V : Type uV) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type uW) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max uV uW)

ComplexGeometry.RealForm.ctorIdx : {V : Type uV} →
  {inst : NormedAddCommGroup V} →
    {inst_1 : NormedSpace ℝ V} →
      {W : Type uW} → {inst_2 : NormedAddCommGroup W} → {inst_3 : NormedSpace ℂ W} → ComplexGeometry.RealForm V W → ℕ

ComplexGeometry.RealForm.decompose : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W) (w : W),
  self.embed (self.re w) + Complex.I • self.embed (self.im w) = w

ComplexGeometry.RealForm.embed : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W

ComplexGeometry.RealForm.im : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V

ComplexGeometry.RealForm.im_I_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W) (v : V), self.im (Complex.I • self.embed v) = v

ComplexGeometry.RealForm.im_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W) (v : V), self.im (self.embed v) = 0

ComplexGeometry.RealForm.mk : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            (embed : V →L[ℝ] W) →
              (re im : W →L[ℝ] V) →
                (∀ (v : V), re (embed v) = v) →
                  (∀ (v : V), im (embed v) = 0) →
                    (∀ (v : V), re (Complex.I • embed v) = 0) →
                      (∀ (v : V), im (Complex.I • embed v) = v) →
                        (∀ (w : W), embed (re w) + Complex.I • embed (im w) = w) → ComplexGeometry.RealForm V W

ComplexGeometry.RealForm.noConfusionType : Sort u →
  {V : Type uV} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : NormedSpace ℝ V] →
        {W : Type uW} →
          [inst_2 : NormedAddCommGroup W] →
            [inst_3 : NormedSpace ℂ W] →
              ComplexGeometry.RealForm V W →
                {V' : Type uV} →
                  [inst' : NormedAddCommGroup V'] →
                    [inst'_1 : NormedSpace ℝ V'] →
                      {W' : Type uW} →
                        [inst'_2 : NormedAddCommGroup W'] →
                          [inst'_3 : NormedSpace ℂ W'] → ComplexGeometry.RealForm V' W' → Sort u

ComplexGeometry.RealForm.pair : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ComplexGeometry.RealForm (V × V) (W × W)

ComplexGeometry.RealForm.re : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → W →L[ℝ] V

ComplexGeometry.RealForm.re_I_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W) (v : V), self.re (Complex.I • self.embed v) = 0

ComplexGeometry.RealForm.re_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (self : ComplexGeometry.RealForm V W) (v : V), self.re (self.embed v) = v

ComplexGeometry.RealForm.rec : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {motive : ComplexGeometry.RealForm V W → Sort u} →
              ((embed : V →L[ℝ] W) →
                  (re im : W →L[ℝ] V) →
                    (re_embed : ∀ (v : V), re (embed v) = v) →
                      (im_embed : ∀ (v : V), im (embed v) = 0) →
                        (re_I_embed : ∀ (v : V), re (Complex.I • embed v) = 0) →
                          (im_I_embed : ∀ (v : V), im (Complex.I • embed v) = v) →
                            (decompose : ∀ (w : W), embed (re w) + Complex.I • embed (im w) = w) →
                              motive
                                { embed := embed, re := re, im := im, re_embed := re_embed, im_embed := im_embed,
                                  re_I_embed := re_I_embed, im_I_embed := im_I_embed, decompose := decompose }) →
                (t : ComplexGeometry.RealForm V W) → motive t

ComplexGeometry.ReflectedTriangle : (G : Type uG) → [inst : Group G] → [MulAction G UpperHalfPlane] → ℕ → ℕ → Type uG

ComplexGeometry.ReflectedTriangle.across_triangles : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  z ∈ closure ↑self.chamber →
    w ∈ closure ↑self.chamber →
      (ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G ((self.reflection 1) w) ↔
        z = w ∧ z ∈ frontier ↑self.chamber)

ComplexGeometry.ReflectedTriangle.antiMobius : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3),
  ∃ a b c d,
    a * d - b * c < 0 ∧
      ∀ (z : UpperHalfPlane), ↑((self.reflection i) z) = (↑a * (starRingEnd ℂ) ↑z + ↑b) / (↑c * (starRingEnd ℂ) ↑z + ↑d)

ComplexGeometry.ReflectedTriangle.chamber : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → TopologicalSpace.Opens UpperHalfPlane

ComplexGeometry.ReflectedTriangle.compactTriangle : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        (self : ComplexGeometry.ReflectedTriangle G m n) →
          ↑(closure (OnePoint.some '' ↑self.chamber)) ≃ₜ ↑(Metric.closedBall 0 1)

ComplexGeometry.ReflectedTriangle.cover : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  ∃ g, g • z ∈ closure ↑self.chamber ∨ (self.reflection 1) (g • z) ∈ closure ↑self.chamber

ComplexGeometry.ReflectedTriangle.ctorIdx : {G : Type uG} →
  {inst : Group G} → {inst_1 : MulAction G UpperHalfPlane} → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → ℕ

ComplexGeometry.ReflectedTriangle.cusp : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane ≃ₜ UpperHalfPlane

ComplexGeometry.ReflectedTriangle.cusp_holomorphic : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Bihol ComplexGeometry.upperAtlas.charts ComplexGeometry.upperAtlas.charts self.cusp

ComplexGeometry.ReflectedTriangle.cusp_shift : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  ↑(self.cusp ((self.g₁ * self.g₂)⁻¹ • z)) = ↑(self.cusp z) + 1

ComplexGeometry.ReflectedTriangle.distinct : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), self.p₁ ≠ self.p₂

ComplexGeometry.ReflectedTriangle.edge_boundary : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n),
  frontier ↑self.chamber = closure ↑self.chamber ∩ {z | ∃ i, (self.reflection i) z = z}

ComplexGeometry.ReflectedTriangle.faithful : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), FaithfulSMul G UpperHalfPlane

ComplexGeometry.ReflectedTriangle.first_order : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), orderOf self.g₁ = m

ComplexGeometry.ReflectedTriangle.first_product : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  self.g₁ • z = (self.reflection 0) ((self.reflection 1) z)

ComplexGeometry.ReflectedTriangle.first_stabilizer : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), MulAction.stabilizer G self.p₁ = Subgroup.zpowers self.g₁

ComplexGeometry.ReflectedTriangle.first_vertex : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n),
  {z | z ∈ closure ↑self.chamber ∧ (self.reflection 0) z = z ∧ (self.reflection 1) z = z} = {self.p₁}

ComplexGeometry.ReflectedTriangle.generators : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), Subgroup.closure {self.g₁, self.g₂} = ⊤

ComplexGeometry.ReflectedTriangle.g₁ : {G : Type uG} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → G

ComplexGeometry.ReflectedTriangle.g₂ : {G : Type uG} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → G

ComplexGeometry.ReflectedTriangle.height : {G : Type uG} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → ℝ

ComplexGeometry.ReflectedTriangle.height_positive : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), 0 < self.height

ComplexGeometry.ReflectedTriangle.holomorphic : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (g : G),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.upperAtlas.charts fun z => g • z

ComplexGeometry.ReflectedTriangle.interior : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (x : ↑(closure (OnePoint.some '' ↑self.chamber))),
  ‖↑(self.compactTriangle x)‖ < 1 ↔ ∃ z ∈ self.chamber, ↑z = ↑x

ComplexGeometry.ReflectedTriangle.involution : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (i : Fin 3) (z : UpperHalfPlane),
  (self.reflection i) ((self.reflection i) z) = z

ComplexGeometry.ReflectedTriangle.mk : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        2 ≤ m ∧ 2 ≤ n ∧ 1 / ↑m + 1 / ↑n < 1 →
          (chamber : TopologicalSpace.Opens UpperHalfPlane) →
            (↑chamber).Nonempty →
              (reflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) →
                (∀ (i : Fin 3) (z : UpperHalfPlane), (reflection i) ((reflection i) z) = z) →
                  (∀ (i : Fin 3),
                      ∃ a b c d,
                        a * d - b * c < 0 ∧
                          ∀ (z : UpperHalfPlane),
                            ↑((reflection i) z) = (↑a * (starRingEnd ℂ) ↑z + ↑b) / (↑c * (starRingEnd ℂ) ↑z + ↑d)) →
                    (compactTriangle : ↑(closure (OnePoint.some '' ↑chamber)) ≃ₜ ↑(Metric.closedBall 0 1)) →
                      (∀ (x : ↑(closure (OnePoint.some '' ↑chamber))),
                          ‖↑(compactTriangle x)‖ < 1 ↔ ∃ z ∈ chamber, ↑z = ↑x) →
                        frontier ↑chamber = closure ↑chamber ∩ {z | ∃ i, (reflection i) z = z} →
                          (p₁ p₂ : UpperHalfPlane) →
                            p₁ ≠ p₂ →
                              {z | z ∈ closure ↑chamber ∧ (reflection 0) z = z ∧ (reflection 1) z = z} = {p₁} →
                                {z | z ∈ closure ↑chamber ∧ (reflection 1) z = z ∧ (reflection 2) z = z} = {p₂} →
                                  (¬∃ z ∈ closure ↑chamber, (reflection 0) z = z ∧ (reflection 2) z = z) →
                                    (g₁ g₂ : G) →
                                      Subgroup.closure {g₁, g₂} = ⊤ →
                                        (∀ (z : UpperHalfPlane), g₁ • z = (reflection 0) ((reflection 1) z)) →
                                          (∀ (z : UpperHalfPlane), g₂ • z = (reflection 1) ((reflection 2) z)) →
                                            orderOf g₁ = m →
                                              orderOf g₂ = n →
                                                FaithfulSMul G UpperHalfPlane →
                                                  ProperlyDiscontinuousSMul G UpperHalfPlane →
                                                    (∀ (g : G),
                                                        ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts
                                                          ComplexGeometry.upperAtlas.charts fun z => g • z) →
                                                      (∀ (z : UpperHalfPlane),
                                                          ∃ g,
                                                            g • z ∈ closure ↑chamber ∨
                                                              (reflection 1) (g • z) ∈ closure ↑chamber) →
                                                        (∀ (z w : UpperHalfPlane),
                                                            z ∈ closure ↑chamber →
                                                              w ∈ closure ↑chamber →
                                                                ComplexGeometry.triangleOrbit G z =
                                                                    ComplexGeometry.triangleOrbit G w →
                                                                  z = w) →
                                                          (∀ (z w : UpperHalfPlane),
                                                              z ∈ closure ↑chamber →
                                                                w ∈ closure ↑chamber →
                                                                  (ComplexGeometry.triangleOrbit G z =
                                                                      ComplexGeometry.triangleOrbit G
                                                                        ((reflection 1) w) ↔
                                                                    z = w ∧ z ∈ frontier ↑chamber)) →
                                                            MulAction.stabilizer G p₁ = Subgroup.zpowers g₁ →
                                                              MulAction.stabilizer G p₂ = Subgroup.zpowers g₂ →
                                                                (∀ (z : UpperHalfPlane),
                                                                    ComplexGeometry.triangleOrbit G z ≠
                                                                        ComplexGeometry.triangleOrbit G p₁ →
                                                                      ComplexGeometry.triangleOrbit G z ≠
                                                                          ComplexGeometry.triangleOrbit G p₂ →
                                                                        MulAction.stabilizer G z = ⊥) →
                                                                  (cusp : UpperHalfPlane ≃ₜ UpperHalfPlane) →
                                                                    ComplexGeometry.Bihol
                                                                        ComplexGeometry.upperAtlas.charts
                                                                        ComplexGeometry.upperAtlas.charts cusp →
                                                                      (∀ (z : UpperHalfPlane),
                                                                          ↑(cusp ((g₁ * g₂)⁻¹ • z)) = ↑(cusp z) + 1) →
                                                                        (height : ℝ) →
                                                                          0 < height →
                                                                            (∀ (g : G),
                                                                                (∃ z,
                                                                                    height < (↑(cusp z)).im ∧
                                                                                      height < (↑(cusp (g • z))).im) →
                                                                                  g ∈ Subgroup.zpowers (g₁ * g₂)⁻¹) →
                                                                              (strip_left : ℝ) →
                                                                                (∀ (z : UpperHalfPlane),
                                                                                    height < (↑(cusp z)).im →
                                                                                      (z ∈ chamber ↔
                                                                                        strip_left < (↑(cusp z)).re ∧
                                                                                          (↑(cusp z)).re <
                                                                                            strip_left + 1 / 2)) →
                                                                                  ComplexGeometry.ReflectedTriangle G m
                                                                                    n

ComplexGeometry.ReflectedTriangle.noConfusionType : Sort u →
  {G : Type uG} →
    [inst : Group G] →
      [inst_1 : MulAction G UpperHalfPlane] →
        {m n : ℕ} →
          ComplexGeometry.ReflectedTriangle G m n →
            {G' : Type uG} →
              [inst' : Group G'] →
                [inst'_1 : MulAction G' UpperHalfPlane] →
                  {m' n' : ℕ} → ComplexGeometry.ReflectedTriangle G' m' n' → Sort u

ComplexGeometry.ReflectedTriangle.no_third_finite_vertex : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n),
  ¬∃ z ∈ closure ↑self.chamber, (self.reflection 0) z = z ∧ (self.reflection 2) z = z

ComplexGeometry.ReflectedTriangle.nonempty : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), (↑self.chamber).Nonempty

ComplexGeometry.ReflectedTriangle.orders : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), 2 ≤ m ∧ 2 ≤ n ∧ 1 / ↑m + 1 / ↑n < 1

ComplexGeometry.ReflectedTriangle.other_stabilizers : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  ComplexGeometry.triangleOrbit G z ≠ ComplexGeometry.triangleOrbit G self.p₁ →
    ComplexGeometry.triangleOrbit G z ≠ ComplexGeometry.triangleOrbit G self.p₂ → MulAction.stabilizer G z = ⊥

ComplexGeometry.ReflectedTriangle.precisely_invariant : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (g : G),
  (∃ z, self.height < (↑(self.cusp z)).im ∧ self.height < (↑(self.cusp (g • z))).im) →
    g ∈ Subgroup.zpowers (self.g₁ * self.g₂)⁻¹

ComplexGeometry.ReflectedTriangle.proper : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), ProperlyDiscontinuousSMul G UpperHalfPlane

ComplexGeometry.ReflectedTriangle.p₁ : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane

ComplexGeometry.ReflectedTriangle.p₂ : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane

ComplexGeometry.ReflectedTriangle.rec : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        {motive : ComplexGeometry.ReflectedTriangle G m n → Sort u} →
          ((orders : 2 ≤ m ∧ 2 ≤ n ∧ 1 / ↑m + 1 / ↑n < 1) →
              (chamber : TopologicalSpace.Opens UpperHalfPlane) →
                (nonempty : (↑chamber).Nonempty) →
                  (reflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) →
                    (involution : ∀ (i : Fin 3) (z : UpperHalfPlane), (reflection i) ((reflection i) z) = z) →
                      (antiMobius :
                          ∀ (i : Fin 3),
                            ∃ a b c d,
                              a * d - b * c < 0 ∧
                                ∀ (z : UpperHalfPlane),
                                  ↑((reflection i) z) =
                                    (↑a * (starRingEnd ℂ) ↑z + ↑b) / (↑c * (starRingEnd ℂ) ↑z + ↑d)) →
                        (compactTriangle : ↑(closure (OnePoint.some '' ↑chamber)) ≃ₜ ↑(Metric.closedBall 0 1)) →
                          (interior :
                              ∀ (x : ↑(closure (OnePoint.some '' ↑chamber))),
                                ‖↑(compactTriangle x)‖ < 1 ↔ ∃ z ∈ chamber, ↑z = ↑x) →
                            (edge_boundary : frontier ↑chamber = closure ↑chamber ∩ {z | ∃ i, (reflection i) z = z}) →
                              (p₁ p₂ : UpperHalfPlane) →
                                (distinct : p₁ ≠ p₂) →
                                  (first_vertex :
                                      {z | z ∈ closure ↑chamber ∧ (reflection 0) z = z ∧ (reflection 1) z = z} = {p₁}) →
                                    (second_vertex :
                                        {z | z ∈ closure ↑chamber ∧ (reflection 1) z = z ∧ (reflection 2) z = z} =
                                          {p₂}) →
                                      (no_third_finite_vertex :
                                          ¬∃ z ∈ closure ↑chamber, (reflection 0) z = z ∧ (reflection 2) z = z) →
                                        (g₁ g₂ : G) →
                                          (generators : Subgroup.closure {g₁, g₂} = ⊤) →
                                            (first_product :
                                                ∀ (z : UpperHalfPlane), g₁ • z = (reflection 0) ((reflection 1) z)) →
                                              (second_product :
                                                  ∀ (z : UpperHalfPlane), g₂ • z = (reflection 1) ((reflection 2) z)) →
                                                (first_order : orderOf g₁ = m) →
                                                  (second_order : orderOf g₂ = n) →
                                                    (faithful : FaithfulSMul G UpperHalfPlane) →
                                                      (proper : ProperlyDiscontinuousSMul G UpperHalfPlane) →
                                                        (holomorphic :
                                                            ∀ (g : G),
                                                              ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts
                                                                ComplexGeometry.upperAtlas.charts fun z => g • z) →
                                                          (cover :
                                                              ∀ (z : UpperHalfPlane),
                                                                ∃ g,
                                                                  g • z ∈ closure ↑chamber ∨
                                                                    (reflection 1) (g • z) ∈ closure ↑chamber) →
                                                            (same_triangle :
                                                                ∀ (z w : UpperHalfPlane),
                                                                  z ∈ closure ↑chamber →
                                                                    w ∈ closure ↑chamber →
                                                                      ComplexGeometry.triangleOrbit G z =
                                                                          ComplexGeometry.triangleOrbit G w →
                                                                        z = w) →
                                                              (across_triangles :
                                                                  ∀ (z w : UpperHalfPlane),
                                                                    z ∈ closure ↑chamber →
                                                                      w ∈ closure ↑chamber →
                                                                        (ComplexGeometry.triangleOrbit G z =
                                                                            ComplexGeometry.triangleOrbit G
                                                                              ((reflection 1) w) ↔
                                                                          z = w ∧ z ∈ frontier ↑chamber)) →
                                                                (first_stabilizer :
                                                                    MulAction.stabilizer G p₁ = Subgroup.zpowers g₁) →
                                                                  (second_stabilizer :
                                                                      MulAction.stabilizer G p₂ = Subgroup.zpowers g₂) →
                                                                    (other_stabilizers :
                                                                        ∀ (z : UpperHalfPlane),
                                                                          ComplexGeometry.triangleOrbit G z ≠
                                                                              ComplexGeometry.triangleOrbit G p₁ →
                                                                            ComplexGeometry.triangleOrbit G z ≠
                                                                                ComplexGeometry.triangleOrbit G p₂ →
                                                                              MulAction.stabilizer G z = ⊥) →
                                                                      (cusp : UpperHalfPlane ≃ₜ UpperHalfPlane) →
                                                                        (cusp_holomorphic :
                                                                            ComplexGeometry.Bihol
                                                                              ComplexGeometry.upperAtlas.charts
                                                                              ComplexGeometry.upperAtlas.charts cusp) →
                                                                          (cusp_shift :
                                                                              ∀ (z : UpperHalfPlane),
                                                                                ↑(cusp ((g₁ * g₂)⁻¹ • z)) =
                                                                                  ↑(cusp z) + 1) →
                                                                            (height : ℝ) →
                                                                              (height_positive : 0 < height) →
                                                                                (precisely_invariant :
                                                                                    ∀ (g : G),
                                                                                      (∃ z,
                                                                                          height < (↑(cusp z)).im ∧
                                                                                            height <
                                                                                              (↑(cusp (g • z))).im) →
                                                                                        g ∈
                                                                                          Subgroup.zpowers
                                                                                            (g₁ * g₂)⁻¹) →
                                                                                  (strip_left : ℝ) →
                                                                                    (strip :
                                                                                        ∀ (z : UpperHalfPlane),
                                                                                          height < (↑(cusp z)).im →
                                                                                            (z ∈ chamber ↔
                                                                                              strip_left <
                                                                                                  (↑(cusp z)).re ∧
                                                                                                (↑(cusp z)).re <
                                                                                                  strip_left + 1 / 2)) →
                                                                                      motive
                                                                                        { orders := orders,
                                                                                          chamber := chamber,
                                                                                          nonempty := nonempty,
                                                                                          reflection := reflection,
                                                                                          involution := involution,
                                                                                          antiMobius := antiMobius,
                                                                                          compactTriangle :=
                                                                                            compactTriangle,
                                                                                          interior := interior,
                                                                                          edge_boundary :=
                                                                                            edge_boundary,
                                                                                          p₁ := p₁, p₂ := p₂,
                                                                                          distinct := distinct,
                                                                                          first_vertex := first_vertex,
                                                                                          second_vertex :=
                                                                                            second_vertex,
                                                                                          no_third_finite_vertex :=
                                                                                            no_third_finite_vertex,
                                                                                          g₁ := g₁, g₂ := g₂,
                                                                                          generators := generators,
                                                                                          first_product :=
                                                                                            first_product,
                                                                                          second_product :=
                                                                                            second_product,
                                                                                          first_order := first_order,
                                                                                          second_order := second_order,
                                                                                          faithful := faithful,
                                                                                          proper := proper,
                                                                                          holomorphic := holomorphic,
                                                                                          cover := cover,
                                                                                          same_triangle :=
                                                                                            same_triangle,
                                                                                          across_triangles :=
                                                                                            across_triangles,
                                                                                          first_stabilizer :=
                                                                                            first_stabilizer,
                                                                                          second_stabilizer :=
                                                                                            second_stabilizer,
                                                                                          other_stabilizers :=
                                                                                            other_stabilizers,
                                                                                          cusp := cusp,
                                                                                          cusp_holomorphic :=
                                                                                            cusp_holomorphic,
                                                                                          cusp_shift := cusp_shift,
                                                                                          height := height,
                                                                                          height_positive :=
                                                                                            height_positive,
                                                                                          precisely_invariant :=
                                                                                            precisely_invariant,
                                                                                          strip_left := strip_left,
                                                                                          strip := strip }) →
            (t : ComplexGeometry.ReflectedTriangle G m n) → motive t

ComplexGeometry.ReflectedTriangle.reflection : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane

ComplexGeometry.ReflectedTriangle.same_triangle : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  z ∈ closure ↑self.chamber →
    w ∈ closure ↑self.chamber → ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G w → z = w

ComplexGeometry.ReflectedTriangle.second_order : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), orderOf self.g₂ = n

ComplexGeometry.ReflectedTriangle.second_product : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  self.g₂ • z = (self.reflection 1) ((self.reflection 2) z)

ComplexGeometry.ReflectedTriangle.second_stabilizer : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n), MulAction.stabilizer G self.p₂ = Subgroup.zpowers self.g₂

ComplexGeometry.ReflectedTriangle.second_vertex : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n),
  {z | z ∈ closure ↑self.chamber ∧ (self.reflection 1) z = z ∧ (self.reflection 2) z = z} = {self.p₂}

ComplexGeometry.ReflectedTriangle.strip : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (self : ComplexGeometry.ReflectedTriangle G m n) (z : UpperHalfPlane),
  self.height < (↑(self.cusp z)).im →
    (z ∈ self.chamber ↔ self.strip_left < (↑(self.cusp z)).re ∧ (↑(self.cusp z)).re < self.strip_left + 1 / 2)

ComplexGeometry.ReflectedTriangle.strip_left : {G : Type uG} →
  [inst : Group G] → [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → ℝ

ComplexGeometry.ResidualLatticeFibre : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) → ComplexGeometry.ExactLatticeExtension D Λ → B → Type uV

ComplexGeometry.RotationChart : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] → [MulAction G S] → ComplexGeometry.Atlas ℂ S → S → OpenPartialHomeomorph S ℂ → Type (max u v)

ComplexGeometry.RotationChart.average : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  ∀ p ∈ self.coordinate.source,
    ↑self.coordinate p = (↑(Fintype.card ↥(MulAction.stabilizer G s)))⁻¹ * ∑ h, (↑(self.character h))⁻¹ * ↑u (↑h • p)

ComplexGeometry.RotationChart.center : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  s ∈ self.coordinate.source

ComplexGeometry.RotationChart.character : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} →
              {u : OpenPartialHomeomorph S ℂ} → ComplexGeometry.RotationChart a s u → ↥(MulAction.stabilizer G s) →* ℂˣ

ComplexGeometry.RotationChart.character_deriv : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u)
  (h : ↥(MulAction.stabilizer G s)), ↑(self.character h) = deriv (fun z => ↑u (↑h • ↑u.symm z)) 0

ComplexGeometry.RotationChart.coordinate : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} → {u : OpenPartialHomeomorph S ℂ} → ComplexGeometry.RotationChart a s u → OpenPartialHomeomorph S ℂ

ComplexGeometry.RotationChart.ctorIdx : {S : Type v} →
  {inst : TopologicalSpace S} →
    {G : Type u} →
      {inst_1 : Group G} →
        {inst_2 : MulAction G S} →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} → {u : OpenPartialHomeomorph S ℂ} → ComplexGeometry.RotationChart a s u → ℕ

ComplexGeometry.RotationChart.effective_image : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u)
  (z : ℂ), (∃ h, ↑(self.character h) = z) ↔ z ^ self.order = 1

ComplexGeometry.RotationChart.equivariant : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u)
  (h : ↥(MulAction.stabilizer G s)),
  ∀ p ∈ self.coordinate.source, ↑self.coordinate (↑h • p) = ↑(self.character h) * ↑self.coordinate p

ComplexGeometry.RotationChart.finite_stabilizer : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  Finite ↥(MulAction.stabilizer G s)

ComplexGeometry.RotationChart.holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  ComplexGeometry.HolOn a.charts inferInstance (↑self.coordinate) self.coordinate.source

ComplexGeometry.RotationChart.invariant : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u)
  (h : ↥(MulAction.stabilizer G s)), ∀ p ∈ self.coordinate.source, ↑h • p ∈ self.coordinate.source

ComplexGeometry.RotationChart.inverse_holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  ComplexGeometry.HolOn inferInstance a.charts (↑self.coordinate.symm) self.coordinate.target

ComplexGeometry.RotationChart.mk : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} →
              {u : OpenPartialHomeomorph S ℂ} →
                (coordinate : OpenPartialHomeomorph S ℂ) →
                  s ∈ coordinate.source →
                    ↑coordinate s = 0 →
                      (radius : ℝ) →
                        0 < radius →
                          coordinate.target = Metric.ball 0 radius →
                            coordinate.source ⊆ u.source →
                              (∀ (h : ↥(MulAction.stabilizer G s)),
                                  ∀ p ∈ coordinate.source, ↑h • p ∈ coordinate.source) →
                                (∀ (g : G),
                                    ((fun p => g • p) '' coordinate.source ∩ coordinate.source).Nonempty →
                                      g ∈ MulAction.stabilizer G s) →
                                  ComplexGeometry.HolOn a.charts inferInstance (↑coordinate) coordinate.source →
                                    ComplexGeometry.HolOn inferInstance a.charts (↑coordinate.symm) coordinate.target →
                                      HasDerivAt (↑coordinate ∘ ↑u.symm) 1 0 →
                                        (character : ↥(MulAction.stabilizer G s) →* ℂˣ) →
                                          (∀ (h : ↥(MulAction.stabilizer G s)),
                                              ↑(character h) = deriv (fun z => ↑u (↑h • ↑u.symm z)) 0) →
                                            (∀ (h : ↥(MulAction.stabilizer G s)),
                                                ∀ p ∈ coordinate.source,
                                                  ↑coordinate (↑h • p) = ↑(character h) * ↑coordinate p) →
                                              (order : ℕ) →
                                                0 < order →
                                                  (∀ (z : ℂ), (∃ h, ↑(character h) = z) ↔ z ^ order = 1) →
                                                    (finite_stabilizer : Finite ↥(MulAction.stabilizer G s)) →
                                                      (∀ p ∈ coordinate.source,
                                                          ↑coordinate p =
                                                            (↑(Fintype.card ↥(MulAction.stabilizer G s)))⁻¹ *
                                                              ∑ h, (↑(character h))⁻¹ * ↑u (↑h • p)) →
                                                        ComplexGeometry.RotationChart a s u

ComplexGeometry.RotationChart.noConfusionType : Sort u_1 →
  {S : Type v} →
    [inst : TopologicalSpace S] →
      {G : Type u} →
        [inst_1 : Group G] →
          [inst_2 : MulAction G S] →
            {a : ComplexGeometry.Atlas ℂ S} →
              {s : S} →
                {u : OpenPartialHomeomorph S ℂ} →
                  ComplexGeometry.RotationChart a s u →
                    {S' : Type v} →
                      [inst' : TopologicalSpace S'] →
                        {G' : Type u} →
                          [inst'_1 : Group G'] →
                            [inst'_2 : MulAction G' S'] →
                              {a' : ComplexGeometry.Atlas ℂ S'} →
                                {s' : S'} →
                                  {u' : OpenPartialHomeomorph S' ℂ} → ComplexGeometry.RotationChart a' s' u' → Sort u_1

ComplexGeometry.RotationChart.normalized : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  HasDerivAt (↑self.coordinate ∘ ↑u.symm) 1 0

ComplexGeometry.RotationChart.order : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} → {u : OpenPartialHomeomorph S ℂ} → ComplexGeometry.RotationChart a s u → ℕ

ComplexGeometry.RotationChart.order_pos : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  0 < self.order

ComplexGeometry.RotationChart.precise : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u)
  (g : G), ((fun p => g • p) '' self.coordinate.source ∩ self.coordinate.source).Nonempty → g ∈ MulAction.stabilizer G s

ComplexGeometry.RotationChart.radius : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} → {u : OpenPartialHomeomorph S ℂ} → ComplexGeometry.RotationChart a s u → ℝ

ComplexGeometry.RotationChart.radius_pos : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  0 < self.radius

ComplexGeometry.RotationChart.rec : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          {a : ComplexGeometry.Atlas ℂ S} →
            {s : S} →
              {u : OpenPartialHomeomorph S ℂ} →
                {motive : ComplexGeometry.RotationChart a s u → Sort u_1} →
                  ((coordinate : OpenPartialHomeomorph S ℂ) →
                      (center : s ∈ coordinate.source) →
                        (value_center : ↑coordinate s = 0) →
                          (radius : ℝ) →
                            (radius_pos : 0 < radius) →
                              (target : coordinate.target = Metric.ball 0 radius) →
                                (source_in_chart : coordinate.source ⊆ u.source) →
                                  (invariant :
                                      ∀ (h : ↥(MulAction.stabilizer G s)),
                                        ∀ p ∈ coordinate.source, ↑h • p ∈ coordinate.source) →
                                    (precise :
                                        ∀ (g : G),
                                          ((fun p => g • p) '' coordinate.source ∩ coordinate.source).Nonempty →
                                            g ∈ MulAction.stabilizer G s) →
                                      (holomorphic :
                                          ComplexGeometry.HolOn a.charts inferInstance (↑coordinate)
                                            coordinate.source) →
                                        (inverse_holomorphic :
                                            ComplexGeometry.HolOn inferInstance a.charts (↑coordinate.symm)
                                              coordinate.target) →
                                          (normalized : HasDerivAt (↑coordinate ∘ ↑u.symm) 1 0) →
                                            (character : ↥(MulAction.stabilizer G s) →* ℂˣ) →
                                              (character_deriv :
                                                  ∀ (h : ↥(MulAction.stabilizer G s)),
                                                    ↑(character h) = deriv (fun z => ↑u (↑h • ↑u.symm z)) 0) →
                                                (equivariant :
                                                    ∀ (h : ↥(MulAction.stabilizer G s)),
                                                      ∀ p ∈ coordinate.source,
                                                        ↑coordinate (↑h • p) = ↑(character h) * ↑coordinate p) →
                                                  (order : ℕ) →
                                                    (order_pos : 0 < order) →
                                                      (effective_image :
                                                          ∀ (z : ℂ), (∃ h, ↑(character h) = z) ↔ z ^ order = 1) →
                                                        (finite_stabilizer : Finite ↥(MulAction.stabilizer G s)) →
                                                          (average :
                                                              ∀ p ∈ coordinate.source,
                                                                ↑coordinate p =
                                                                  (↑(Fintype.card ↥(MulAction.stabilizer G s)))⁻¹ *
                                                                    ∑ h, (↑(character h))⁻¹ * ↑u (↑h • p)) →
                                                            motive
                                                              { coordinate := coordinate, center := center,
                                                                value_center := value_center, radius := radius,
                                                                radius_pos := radius_pos, target := target,
                                                                source_in_chart := source_in_chart,
                                                                invariant := invariant, precise := precise,
                                                                holomorphic := holomorphic,
                                                                inverse_holomorphic := inverse_holomorphic,
                                                                normalized := normalized, character := character,
                                                                character_deriv := character_deriv,
                                                                equivariant := equivariant, order := order,
                                                                order_pos := order_pos,
                                                                effective_image := effective_image,
                                                                finite_stabilizer := finite_stabilizer,
                                                                average := average }) →
                    (t : ComplexGeometry.RotationChart a s u) → motive t

ComplexGeometry.RotationChart.source_in_chart : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  self.coordinate.source ⊆ u.source

ComplexGeometry.RotationChart.target : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  self.coordinate.target = Metric.ball 0 self.radius

ComplexGeometry.RotationChart.value_center : ∀ {S : Type v} [inst : TopologicalSpace S] {G : Type u} [inst_1 : Group G] [inst_2 : MulAction G S]
  {a : ComplexGeometry.Atlas ℂ S} {s : S} {u : OpenPartialHomeomorph S ℂ} (self : ComplexGeometry.RotationChart a s u),
  ↑self.coordinate s = 0

ComplexGeometry.Smooth : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℝ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop

ComplexGeometry.Submersive : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop

ComplexGeometry.SymplecticBasisData : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ℕ → Type (max uV uW)

ComplexGeometry.SymplecticBasisData.complexBasis : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → ComplexGeometry.GraphComplex r ≃ₗ[ℂ] W

ComplexGeometry.SymplecticBasisData.ctorIdx : {V : Type uV} →
  {inst : NormedAddCommGroup V} →
    {inst_1 : NormedSpace ℝ V} →
      {W : Type uW} →
        {inst_2 : NormedAddCommGroup W} →
          {inst_3 : NormedSpace ℂ W} →
            {R : ComplexGeometry.RealForm V W} → {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → ℕ

ComplexGeometry.SymplecticBasisData.form : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} → {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → W →ₗ[ℂ] W →ₗ[ℂ] ℂ

ComplexGeometry.SymplecticBasisData.form_coordinates : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ} (self : ComplexGeometry.SymplecticBasisData R r)
  (x y : ComplexGeometry.GraphComplex r),
  (self.form (self.complexBasis x)) (self.complexBasis y) = ComplexGeometry.standardSymplectic x y

ComplexGeometry.SymplecticBasisData.mk : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                (realBasis : ComplexGeometry.GraphReal r ≃ₗ[ℝ] V) →
                  (complexBasis : ComplexGeometry.GraphComplex r ≃ₗ[ℂ] W) →
                    (∀ (v : (Fin r → ℝ) × (Fin r → ℝ)),
                        complexBasis ((ComplexGeometry.normalizedRealForm r).embed v) = R.embed (realBasis v)) →
                      (form : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) →
                        (∀ (x y : ComplexGeometry.GraphComplex r),
                            (form (complexBasis x)) (complexBasis y) = ComplexGeometry.standardSymplectic x y) →
                          ComplexGeometry.SymplecticBasisData R r

ComplexGeometry.SymplecticBasisData.noConfusionType : Sort u →
  {V : Type uV} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : NormedSpace ℝ V] →
        {W : Type uW} →
          [inst_2 : NormedAddCommGroup W] →
            [inst_3 : NormedSpace ℂ W] →
              {R : ComplexGeometry.RealForm V W} →
                {r : ℕ} →
                  ComplexGeometry.SymplecticBasisData R r →
                    {V' : Type uV} →
                      [inst' : NormedAddCommGroup V'] →
                        [inst'_1 : NormedSpace ℝ V'] →
                          {W' : Type uW} →
                            [inst'_2 : NormedAddCommGroup W'] →
                              [inst'_3 : NormedSpace ℂ W'] →
                                {R' : ComplexGeometry.RealForm V' W'} →
                                  {r' : ℕ} → ComplexGeometry.SymplecticBasisData R' r' → Sort u

ComplexGeometry.SymplecticBasisData.realBasis : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → ComplexGeometry.GraphReal r ≃ₗ[ℝ] V

ComplexGeometry.SymplecticBasisData.real_compatible : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ} (self : ComplexGeometry.SymplecticBasisData R r)
  (v : (Fin r → ℝ) × (Fin r → ℝ)),
  self.complexBasis ((ComplexGeometry.normalizedRealForm r).embed v) = R.embed (self.realBasis v)

ComplexGeometry.SymplecticBasisData.rec : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                {motive : ComplexGeometry.SymplecticBasisData R r → Sort u} →
                  ((realBasis : ComplexGeometry.GraphReal r ≃ₗ[ℝ] V) →
                      (complexBasis : ComplexGeometry.GraphComplex r ≃ₗ[ℂ] W) →
                        (real_compatible :
                            ∀ (v : (Fin r → ℝ) × (Fin r → ℝ)),
                              complexBasis ((ComplexGeometry.normalizedRealForm r).embed v) = R.embed (realBasis v)) →
                          (form : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) →
                            (form_coordinates :
                                ∀ (x y : ComplexGeometry.GraphComplex r),
                                  (form (complexBasis x)) (complexBasis y) = ComplexGeometry.standardSymplectic x y) →
                              motive
                                { realBasis := realBasis, complexBasis := complexBasis,
                                  real_compatible := real_compatible, form := form,
                                  form_coordinates := form_coordinates }) →
                    (t : ComplexGeometry.SymplecticBasisData R r) → motive t

ComplexGeometry.TorsorSection : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} → {L : ComplexGeometry.LineTransition a ι} → ComplexGeometry.AffineLineTorsor L → Type (max uI uX)

ComplexGeometry.TorsorSection.coefficient : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {T : ComplexGeometry.AffineLineTorsor L} → ComplexGeometry.TorsorSection T → ι → X → ℂ

ComplexGeometry.TorsorSection.ctorIdx : {X : Type uX} →
  {inst : TopologicalSpace X} →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {T : ComplexGeometry.AffineLineTorsor L} → ComplexGeometry.TorsorSection T → ℕ

ComplexGeometry.TorsorSection.holomorphic : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {T : ComplexGeometry.AffineLineTorsor L}
  (self : ComplexGeometry.TorsorSection T) (i : ι),
  ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (self.coefficient i) ↑(L.domain i)

ComplexGeometry.TorsorSection.mk : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {T : ComplexGeometry.AffineLineTorsor L} →
            (coefficient : ι → X → ℂ) →
              (∀ (i : ι), ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i) ↑(L.domain i)) →
                (∀ (i : ι), ∀ x ∉ L.domain i, coefficient i x = 0) →
                  (∀ (i j : ι),
                      ∀ x ∈ L.domain i,
                        x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x + T.shift i j x) →
                    ComplexGeometry.TorsorSection T

ComplexGeometry.TorsorSection.noConfusionType : Sort u →
  {X : Type uX} →
    [inst : TopologicalSpace X] →
      {a : ComplexGeometry.Atlas ℂ X} →
        {ι : Type uI} →
          {L : ComplexGeometry.LineTransition a ι} →
            {T : ComplexGeometry.AffineLineTorsor L} →
              ComplexGeometry.TorsorSection T →
                {X' : Type uX} →
                  [inst' : TopologicalSpace X'] →
                    {a' : ComplexGeometry.Atlas ℂ X'} →
                      {ι' : Type uI} →
                        {L' : ComplexGeometry.LineTransition a' ι'} →
                          {T' : ComplexGeometry.AffineLineTorsor L'} → ComplexGeometry.TorsorSection T' → Sort u

ComplexGeometry.TorsorSection.outside : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {T : ComplexGeometry.AffineLineTorsor L}
  (self : ComplexGeometry.TorsorSection T) (i : ι), ∀ x ∉ L.domain i, self.coefficient i x = 0

ComplexGeometry.TorsorSection.overlap : ∀ {X : Type uX} [inst : TopologicalSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI}
  {L : ComplexGeometry.LineTransition a ι} {T : ComplexGeometry.AffineLineTorsor L}
  (self : ComplexGeometry.TorsorSection T) (i j : ι),
  ∀ x ∈ L.domain i, x ∈ L.domain j → self.coefficient i x = L.change i j x * self.coefficient j x + T.shift i j x

ComplexGeometry.TorsorSection.rec : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        {L : ComplexGeometry.LineTransition a ι} →
          {T : ComplexGeometry.AffineLineTorsor L} →
            {motive : ComplexGeometry.TorsorSection T → Sort u} →
              ((coefficient : ι → X → ℂ) →
                  (holomorphic :
                      ∀ (i : ι),
                        ComplexGeometry.HolOn a.charts ComplexGeometry.complexCharts (coefficient i) ↑(L.domain i)) →
                    (outside : ∀ (i : ι), ∀ x ∉ L.domain i, coefficient i x = 0) →
                      (overlap :
                          ∀ (i j : ι),
                            ∀ x ∈ L.domain i,
                              x ∈ L.domain j → coefficient i x = L.change i j x * coefficient j x + T.shift i j x) →
                        motive
                          { coefficient := coefficient, holomorphic := holomorphic, outside := outside,
                            overlap := overlap }) →
                (t : ComplexGeometry.TorsorSection T) → motive t

ComplexGeometry.TriangleCornerSector : TopologicalSpace.Opens UpperHalfPlane →
  (Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) → UpperHalfPlane → ℕ → Fin 3 → Fin 3 → Prop

ComplexGeometry.affineSection_constant : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R' : ComplexGeometry.RealForm V' W'}
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (t : V'), ComplexGeometry.HolomorphicAffineSection P' h fun x => t

ComplexGeometry.affineSection_frame_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {J : Type u} (Q : J → ComplexGeometry.QuotientFrame P)
  (h : B → B),
  ComplexGeometry.Hol a.charts a.charts h →
    ∀ (t : B → V),
      (∀ (b : B), ∃ j, h b ∈ (Q j).domain) →
        (ComplexGeometry.HolomorphicAffineSection P h t ↔
          ∀ (j : J),
            ComplexGeometry.HolOn a.charts inferInstance (fun b => ((Q j).matrix (h b)) (R.embed (t b)))
              (h ⁻¹' ↑(Q j).domain))

ComplexGeometry.affineSection_iff_differential : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R' : ComplexGeometry.RealForm V' W'}
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (t : B → V'),
      ComplexGeometry.Smooth a.charts inferInstance t →
        (ComplexGeometry.HolomorphicAffineSection P' h t ↔
          ∀ (b : B) (v : E), (mfderiv% t b) (Complex.I • v) = (ComplexGeometry.fibreJ P' (h b)) ((mfderiv% t b) v))

ComplexGeometry.affineSection_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R' : ComplexGeometry.RealForm V' W'}
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (t : B → V'), ComplexGeometry.HolomorphicAffineSection P' h t → ComplexGeometry.Smooth a.charts inferInstance t

ComplexGeometry.affineTorusAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} →
                                          ComplexGeometry.AffineTorusData P Λ → MulAction G (B × V ⧸ Λ)

ComplexGeometry.affineTorusAction_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B]
  {Λ : Submodule ℤ V} (D : ComplexGeometry.AffineTorusData P Λ) (g : G) (b : B) (x : V),
  g • (b, Λ.mkQ x) = (g • b, Λ.mkQ ((D.linear g) x) + D.shift g b)

ComplexGeometry.affineTorusAction_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B]
  {Λ : Submodule ℤ V} [T2Space B] [SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (D : ComplexGeometry.AffineTorusData P Λ) (g : G),
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p => g • p

ComplexGeometry.affine_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [inst_12 : FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [inst_21 : FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B ≃ₜ B'),
  ComplexGeometry.Bihol a.charts a'.charts h →
    ∀ (A : V ≃L[ℝ] V'),
      ComplexGeometry.Covariant P P' ⇑h ↑A →
        ∀ (t : B → V'), ComplexGeometry.HolomorphicAffineSection P' (⇑h) t → ∃ f, ComplexGeometry.Bihol ⋯ ⋯ f ∧ ⋯ ∧ ⋯

ComplexGeometry.affine_coordinate_cocycle : ∀ {B : Type uB} [TopologicalSpace B] {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {F : Type uF} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {G : Type u} [inst_6 : Group G] [inst_7 : MulAction G B] (A : G → V ≃L[ℝ] V) (t : G → B → V),
  (∀ (g h : G) (x : V), (A (g * h)) x = (A g) ((A h) x)) →
    (∀ (g h : G) (b : B), t (g * h) b = (A g) (t h b) + t g (h • b)) →
      ∀ (L : B → V ≃L[ℝ] F) (C : G → B → F →L[ℂ] F),
        (∀ (g : G) (b : B) (x : V), (L (g • b)) ((A g) x) = (C g b) ((L b) x)) →
          ∀ (g h : G) (b : B),
            C (g * h) b = C g (h • b) ∘SL C h b ∧
              (L ((g * h) • b)) (t (g * h) b) = (C g (h • b)) ((L (h • b)) (t h b)) + (L (g • h • b)) (t g (h • b))

ComplexGeometry.affine_hol_iff : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [inst_12 : FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [inst_21 : FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (t : B → V'),
          (ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts fun p =>
              (h p.1, ⋯)) ↔
            ComplexGeometry.HolomorphicAffineSection P' h t

ComplexGeometry.affine_lift_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {Λ : Submodule ℤ V} [DiscreteTopology ↥Λ] (h : B → B),
  ComplexGeometry.Hol a.charts a.charts h →
    ∀ (t t' : B → V) (U : Set B),
      IsOpen U →
        ContinuousOn t U →
          ContinuousOn t' U →
            (∀ b ∈ U, Λ.mkQ (t b) = Λ.mkQ (t' b)) →
              (ComplexGeometry.AffineSectionOn P h t U ↔ ComplexGeometry.AffineSectionOn P h t' U)

ComplexGeometry.affine_torus_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [inst_12 : FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [inst_21 : FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ]
  (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ'] (h : B ≃ₜ B'),
  ComplexGeometry.Bihol a.charts a'.charts h → ∀ (A : V ≃L[ℝ] V'), ComplexGeometry.Covariant P P' ⇑h ⋯ → ⋯ → ⋯

ComplexGeometry.affine_torus_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [inst_12 : FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [inst_21 : FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ]
  (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ'] (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (A : V →L[ℝ] V'), ComplexGeometry.Covariant P P' h A → ⋯ → ⋯

ComplexGeometry.affine_vector_action : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {G : Type u} [inst_13 : Group G] [inst_14 : MulAction G B]
  (A : G → V ≃L[ℝ] V) (t : G → B → V),
  (∀ (x : V), (A 1) x = x) →
    (∀ (g h : G) (x : V), (A (g * h)) x = (A g) ((A h) x)) →
      (∀ (b : B), t 1 b = 0) →
        (∀ (g h : G) (b : B), t (g * h) b = (A g) (t h b) + t g (h • b)) →
          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
            (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(A g)) →
              (∀ (g : G), ComplexGeometry.HolomorphicAffineSection P (fun b => g • b) (t g)) →
                ∃ action,
                  (∀ (g : G) (b : B) (x : V), SMul.smul g (b, x) = (g • b, (A g) x + t g b)) ∧
                    ∀ (g : G),
                      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts
                        fun p => g • p

ComplexGeometry.alternating_compatibility : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
  (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P))
  (omegaForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ),
  (∀ (x y : V), (Ω (R.embed x)) (R.embed y) = ↑((omegaForm x) y)) →
    ((∀ (x y : V),
        (omegaForm (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) x))
            (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) y) =
          (omegaForm x) y) ↔
      ∀ x ∈ P, ∀ y ∈ P, (Ω x) y = 0)

ComplexGeometry.base_coordinate_change : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {F : Type uF}
  [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {E' : Type v} [inst_4 : NormedAddCommGroup E']
  [inst_5 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E'] (g : E → E') (U : Set E),
  ContDiffOn ℂ 1 g U → ContDiffOn ℂ 1 (fun p => (g p.1, p.2)) (U ×ˢ Set.univ)

ComplexGeometry.branchedCover_unique_based_lift : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY} [inst_1 : TopologicalSpace Y] {Z : Type uZ}
  [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c) (f : X → Z) [T2Space X] [T2Space Y]
  [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z] [ConnectedSpace X]
  [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          ∀ [SimplyConnectedSpace X] (x₀ : X),
            f x₀ ∉ p.branchValues →
              ∀ (y₀ : Y), p.map y₀ = f x₀ → ∃! g, ComplexGeometry.Hol a.charts b.charts g ∧ p.map ∘ g = f ∧ g x₀ = y₀

ComplexGeometry.centeredCurveChart_exists : ∀ {X : Type uX} [inst : TopologicalSpace X] (a : ComplexGeometry.Atlas ℂ X) (x : X),
  Nonempty (ComplexGeometry.CenteredCurveChart a x)

ComplexGeometry.coarse_projection : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {X : Type w} [inst_7 : TopologicalSpace X]
  [inst_8 : MulAction G X] {H : Type uE} [inst_9 : NormedAddCommGroup H] [inst_10 : NormedSpace ℂ H]
  (c : ComplexGeometry.Atlas H X) (hX : ∀ (g : G), ComplexGeometry.Hol c.charts c.charts fun x => g • x) {Q : Type uB}
  [inst_11 : TopologicalSpace Q] (q : X → Q) (hq : IsQuotientCoveringMap q G) (p : X → S),
  ComplexGeometry.Hol c.charts a.charts p →
    (∀ (g : G) (x : X), p (g • x) = g • p x) →
      ∃ f,
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas c hq hX).charts
            (ComplexGeometry.surfaceQuotientAtlas a hG).charts f ∧
          ∀ (x : X), f (q x) = ⟦p x⟧

ComplexGeometry.compactTransporterFinite_iff : ∀ {G : Type uG} [inst : Group G] {X : Type uB} [inst_1 : TopologicalSpace X] [inst_2 : MulAction G X],
  ComplexGeometry.CompactTransporterFinite ↔ ProperlyDiscontinuousSMul G X

ComplexGeometry.completedPullbackEvaluation : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → ComplexGeometry.CompletedPullback a b c p f → Y

ComplexGeometry.completedPullbackEvaluation_germ : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY} [inst_1 : TopologicalSpace Y] {Z : Type uZ}
  [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c) (f : X → Z) (x : X)
  (g : ComplexGeometry.LiftGerm a b c p f x) (φ : X → Y),
  ↑g = ↑φ → ComplexGeometry.completedPullbackEvaluation a b c p f ⟨x, g⟩ = φ x

ComplexGeometry.completedPullbackProjection : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → ComplexGeometry.CompletedPullback a b c p f → X

ComplexGeometry.completedPullbackTopology : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → TopologicalSpace (ComplexGeometry.CompletedPullback a b c p f)

ComplexGeometry.completedPullback_regular_fibre : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY} [inst_1 : TopologicalSpace Y] {Z : Type uZ}
  [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c) (f : X → Z) [T2Space X] [T2Space Y]
  [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z] [ConnectedSpace X]
  [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          ∀ (x : X),
            f x ∉ p.branchValues →
              Function.Bijective fun g => ⟨ComplexGeometry.completedPullbackEvaluation a b c p f ⟨x, g⟩, ⋯⟩

ComplexGeometry.completedPullback_unbranched : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY} [inst_1 : TopologicalSpace Y] {Z : Type uZ}
  [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X) (b : ComplexGeometry.Atlas ℂ Y)
  (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c) (f : X → Z) [T2Space X] [T2Space Y]
  [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z] [ConnectedSpace X]
  [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          IsCoveringMap (ComplexGeometry.completedPullbackProjection a b c p f) ∧
            Function.Surjective (ComplexGeometry.completedPullbackProjection a b c p f) ∧
              T2Space (ComplexGeometry.CompletedPullback a b c p f) ∧
                ∃ d,
                  ComplexGeometry.Hol d.charts a.charts (ComplexGeometry.completedPullbackProjection a b c p f) ∧
                    ComplexGeometry.Hol d.charts b.charts (ComplexGeometry.completedPullbackEvaluation a b c p f) ∧
                      p.map ∘ ComplexGeometry.completedPullbackEvaluation a b c p f =
                        f ∘ ComplexGeometry.completedPullbackProjection a b c p f

ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ

ComplexGeometry.complex_differentiable_iff : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {F : Type uF} [inst_2 : NormedAddCommGroup F]
  [inst_3 : NormedSpace ℂ F] {f : E → F} {x : E},
  DifferentiableAt ℝ f x → (DifferentiableAt ℂ f x ↔ ∃ A, ContinuousLinearMap.restrictScalars ℝ A = fderiv ℝ f x)

ComplexGeometry.complexify : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type w} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type uW} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'

ComplexGeometry.complexify_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {V' : Type w}
  [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V') (w : W),
  (ComplexGeometry.complexify R R' A) w = R'.embed (A (R.re w)) + Complex.I • R'.embed (A (R.im w))

ComplexGeometry.complexify_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {V' : Type w}
  [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V') (v : V),
  (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)

ComplexGeometry.conjugate : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → Submodule ℂ W → Submodule ℂ W

ComplexGeometry.constantAffineHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G → B × V ≃ₜ B × V

ComplexGeometry.constantAffineMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.ConstantAffineAction a V G) →
                          B × V → ComplexGeometry.ConstantAffineQuotient D

ComplexGeometry.constantAffineQuotientAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                [FiniteDimensional ℂ E] →
                  {V : Type uV} →
                    [inst_7 : NormedAddCommGroup V] →
                      [inst_8 : NormedSpace ℝ V] →
                        [FiniteDimensional ℝ V] →
                          {W : Type uW} →
                            [inst_10 : NormedAddCommGroup W] →
                              [inst_11 : NormedSpace ℂ W] →
                                [FiniteDimensional ℂ W] →
                                  {F : Type uF} →
                                    [inst_13 : NormedAddCommGroup F] →
                                      [inst_14 : NormedSpace ℂ F] →
                                        [FiniteDimensional ℂ F] →
                                          {a : ComplexGeometry.Atlas E B} →
                                            {R : ComplexGeometry.RealForm V W} →
                                              {G : Type uG} →
                                                [inst_16 : Group G] →
                                                  [inst_17 : MulAction G B] →
                                                    (D : ComplexGeometry.ConstantAffineAction a V G) →
                                                      IsCancelSMul G (B × V) →
                                                        ProperlyDiscontinuousSMul G (B × V) →
                                                          (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                                            (∀ (g : G),
                                                                ComplexGeometry.Covariant P P (fun b => g • b)
                                                                  ↑(D.linear g)) →
                                                              ComplexGeometry.Atlas (E × F)
                                                                (ComplexGeometry.ConstantAffineQuotient D)

ComplexGeometry.constantAffineQuotientAtlas_descent : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V]
  [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W]
  [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F]
  [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_16 : Group G] [inst_17 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (totalFree : IsCancelSMul G (B × V)) (totalProper : ProperlyDiscontinuousSMul G (B × V))
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) {Y : Type uY}
  [inst_18 : TopologicalSpace Y] {H : Type uH} [inst_19 : NormedAddCommGroup H] [inst_20 : NormedSpace ℂ H]
  (b : ComplexGeometry.Atlas H Y) (f : B → Y),
  ComplexGeometry.Hol a.charts b.charts f →
    (∀ (g : G) (z : B), f (g • z) = f z) →
      ∃! fbar,
        ComplexGeometry.Hol (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts b.charts
            fbar ∧
          ∀ (z : B) (x : V), fbar (ComplexGeometry.constantAffineMk D (z, x)) = f z

ComplexGeometry.constantAffineQuotientAtlas_projection : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V]
  [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W]
  [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F]
  [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_16 : Group G] [inst_17 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (totalFree : IsCancelSMul G (B × V)) (totalProper : ProperlyDiscontinuousSMul G (B × V))
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts
    (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts
    (ComplexGeometry.constantAffineMk D)

ComplexGeometry.constantAffineQuotientAtlas_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V]
  [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W]
  [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F]
  [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_16 : Group G] [inst_17 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (totalFree : IsCancelSMul G (B × V)) (totalProper : ProperlyDiscontinuousSMul G (B × V))
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g))
  (c : ChartedSpace (E × V) (ComplexGeometry.ConstantAffineQuotient D)),
  IsLocalDiffeomorph (modelWithCornersSelf ℝ (E × V)) (modelWithCornersSelf ℝ (E × V)) (↑⊤)
      (ComplexGeometry.constantAffineMk D) →
    ComplexGeometry.Smooth (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts c id ∧
      ComplexGeometry.Smooth c (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts id

ComplexGeometry.constantAffineQuotientTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.ConstantAffineAction a V G) →
                          TopologicalSpace (ComplexGeometry.ConstantAffineQuotient D)

ComplexGeometry.constantAffineQuotient_topology : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B}
  {G : Type uG} [inst_10 : Group G] [inst_11 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G),
  IsCancelSMul G (B × V) →
    ProperlyDiscontinuousSMul G (B × V) →
      IsQuotientCoveringMap (ComplexGeometry.constantAffineMk D) G ∧
        T2Space (ComplexGeometry.ConstantAffineQuotient D) ∧
          SecondCountableTopology (ComplexGeometry.ConstantAffineQuotient D)

ComplexGeometry.constantAffine_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_13 : Group G] [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G),
      ComplexGeometry.Bihol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts
        (ComplexGeometry.constantAffineHomeomorph D g)

ComplexGeometry.constantAffine_constant_section : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_13 : Group G] [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (g : G),
  ComplexGeometry.HolomorphicAffineSection P (fun b => g • b) fun x => D.shift g

ComplexGeometry.constantAffine_frame_equation : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_13 : Group G] [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G) (Q Q' : ComplexGeometry.QuotientFrame P),
      ∃ C,
        ComplexGeometry.HolOn a.charts inferInstance C (↑Q.domain ∩ (fun b => g • b) ⁻¹' ↑Q'.domain) ∧
          ∀ b ∈ ↑Q.domain ∩ (fun b => g • b) ⁻¹' ↑Q'.domain,
            Function.Bijective ⇑(C b) ∧
              (∀ (w : W),
                  (Q'.matrix (g • b)) ((ComplexGeometry.complexify R R ↑(D.linear g)) w) = (C b) ((Q.matrix b) w)) ∧
                ∀ (x : V),
                  (Q'.matrix (g • b)) (R.embed ((D.linear g) x + D.shift g)) =
                    (C b) ((Q.matrix b) (R.embed x)) + (Q'.matrix (g • b)) (R.embed (D.shift g))

ComplexGeometry.constantAffine_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_13 : Group G] [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G),
      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p => g • p

ComplexGeometry.constant_section_coordinates : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P) (x : V),
  ComplexGeometry.HolOn a.charts inferInstance (fun b => (Q.matrix b) (R.embed x)) ↑Q.domain

ComplexGeometry.constant_translation : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (x : V),
  (ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p =>
      (p.1, p.2 + x)) ∧
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p =>
      (p.1, p.2 - x)

ComplexGeometry.constant_translation_coordinates : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P) (b : B) (x t : V),
  (Q.matrix b) (R.embed (x + t)) = (Q.matrix b) (R.embed x) + (Q.matrix b) (R.embed t)

ComplexGeometry.contDiffAt_chartRep_of_contMDiffAt_hol : ∀ {X : Type u} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] {Y : Type v} [inst_2 : NormedAddCommGroup Y]
  [inst_3 : NormedSpace ℂ Y] {M : Type w} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace X M] {N : Type uB}
  [inst_6 : TopologicalSpace N] [inst_7 : ChartedSpace Y N] {f : M → N} {x : M},
  ContMDiffAt (modelWithCornersSelf ℂ X) (modelWithCornersSelf ℂ Y) 1 f x →
    ContDiffAt ℂ 1 (↑(chartAt Y (f x)) ∘ f ∘ ↑(chartAt X x).symm) (↑(chartAt X x) x)

ComplexGeometry.covariance_iff_intertwines : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B') (A : V ≃L[ℝ] V'),
  ComplexGeometry.Covariant P P' h ↑A ↔
    ∀ (b : B) (x : V), A ((ComplexGeometry.fibreJ P b) x) = (ComplexGeometry.fibreJ P' (h b)) (A x)

ComplexGeometry.curveLocalFunction : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → X → ℂ → ℂ

ComplexGeometry.curveMeromorphicOrder : {X : Type uX} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → X → WithTop ℤ

ComplexGeometry.curveMeromorphicOrder_chart : ∀ {X : Type uX} [inst : TopologicalSpace X] (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    ∀ (x : X) (c : ComplexGeometry.CenteredCurveChart a x),
      ComplexGeometry.curveMeromorphicOrder a f x = meromorphicOrderAt (f ∘ ↑c.chart.symm) 0

ComplexGeometry.curveMeromorphic_coordinate_independent : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ) (x : X) (c d : ComplexGeometry.CenteredCurveChart a x),
  MeromorphicNFAt (f ∘ ↑c.chart.symm) 0 ↔ MeromorphicNFAt (f ∘ ↑d.chart.symm) 0

ComplexGeometry.curveMeromorphic_finite_order : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f → (∃ x, f x ≠ 0) → ∀ (x : X), ComplexGeometry.curveMeromorphicOrder a f x ≠ ⊤

ComplexGeometry.curveMeromorphic_holomorphic_iff : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    (ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f ↔
      ∀ (x : X), 0 ≤ ComplexGeometry.curveMeromorphicOrder a f x)

ComplexGeometry.curveMeromorphic_root : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) [SimplyConnectedSpace X] (r : ℕ),
  0 < r →
    ∀ (f : X → ℂ),
      ComplexGeometry.CurveMeromorphic a f →
        (∃ x, f x ≠ 0) →
          (∀ (x : X), ∃ n, ComplexGeometry.curveMeromorphicOrder a f x = ↑↑r * ↑n) →
            ∃ g,
              ComplexGeometry.CurveMeromorphic a g ∧
                (∀ (x : X), g x ^ r = f x) ∧
                  (∀ (x : X),
                      ↑r * ComplexGeometry.curveMeromorphicOrder a g x = ComplexGeometry.curveMeromorphicOrder a f x) ∧
                    ∀ (h : X → ℂ),
                      ComplexGeometry.CurveMeromorphic a h →
                        (∀ (x : X), h x ^ r = f x) → ∃ ζ, ζ ^ r = 1 ∧ ∀ (x : X), h x = ζ * g x

ComplexGeometry.curveMeromorphic_root_based_unique : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (r : ℕ),
  0 < r →
    ∀ (f g h : X → ℂ),
      ComplexGeometry.CurveMeromorphic a g →
        ComplexGeometry.CurveMeromorphic a h →
          (∀ (x : X), g x ^ r = f x) → (∀ (x : X), h x ^ r = f x) → ∀ (x₀ : X), f x₀ ≠ 0 → g x₀ = h x₀ → g = h

ComplexGeometry.curveMultiplicity : {X : Type uX} →
  [inst : TopologicalSpace X] →
    ComplexGeometry.Atlas ℂ X →
      {Y : Type uY} → [inst : TopologicalSpace Y] → ComplexGeometry.Atlas ℂ Y → (X → Y) → X → ℕ∞

ComplexGeometry.cyclicAffineMap : ℂ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ × ℂ → ℂ × ℂ

ComplexGeometry.cyclicLineNorm : ℕ → ℂ → (ℂ → ℂ) → ℂ → ℂ

ComplexGeometry.cyclic_affine_invariant_section : ∀ (m : ℕ),
  0 < m →
    ∀ (ζ : ℂ),
      IsPrimitiveRoot ζ m →
        ∀ (R : ℝ),
          0 < R →
            ∀ (a b : ℂ → ℂ),
              AnalyticOnNhd ℂ a (Metric.ball 0 R) →
                AnalyticOnNhd ℂ b (Metric.ball 0 R) →
                  (∀ (p : ℂ × ℂ), p.1 ∈ Metric.ball 0 R → (ComplexGeometry.cyclicAffineMap ζ a b)^[m] p = p) →
                    ∃ f,
                      AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
                        (∀ w ∈ Metric.ball 0 R, f (ζ * w) = a w * f w + b w) ∧
                          ∀ w ∈ Metric.ball 0 R,
                            f w =
                              (↑m)⁻¹ *
                                ∑ j ∈ Finset.range m, ((ComplexGeometry.cyclicAffineMap ζ a b)^[j] ((ζ ^ j)⁻¹ * w, 0)).2

ComplexGeometry.cyclic_character_descent : ∀ (m r : ℕ),
  0 < m →
    r < m →
      ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ m →
          ∀ (R : ℝ),
            0 < R →
              ∀ (f : ℂ → ℂ),
                AnalyticOnNhd ℂ f (Metric.ball 0 R) →
                  (∀ z ∈ Metric.ball 0 R, f (ζ * z) = ζ ^ r * f z) →
                    ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 (R ^ m)) ∧ ∀ z ∈ Metric.ball 0 R, f z = z ^ r * F (z ^ m)

ComplexGeometry.cyclic_line_eigenframe : ∀ (m r : ℕ),
  0 < m →
    r < m →
      ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ m →
          ∀ (R : ℝ),
            0 < R →
              ∀ (a : ℂ → ℂ),
                AnalyticOnNhd ℂ a (Metric.ball 0 R) →
                  a 0 = ζ ^ r →
                    (∀ w ∈ Metric.ball 0 R, ComplexGeometry.cyclicLineNorm m ζ a w = 1) →
                      ∃ ρ,
                        0 < ρ ∧
                          ρ ≤ R ∧
                            ∃ e,
                              AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧
                                e 0 = 1 ∧
                                  (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
                                    (∀ w ∈ Metric.ball 0 ρ, a w * e w = ζ ^ r * e (ζ * w)) ∧
                                      ∀ (f : ℂ → ℂ),
                                        AnalyticOnNhd ℂ f (Metric.ball 0 ρ) →
                                          (∀ w ∈ Metric.ball 0 ρ, f (ζ * w) = a w * f w) →
                                            ∃ F,
                                              AnalyticOnNhd ℂ F (Metric.ball 0 (ρ ^ m)) ∧
                                                (∀ w ∈ Metric.ball 0 ρ, f w = w ^ r * e w * F (w ^ m)) ∧
                                                  ∀ (H : ℂ → ℂ),
                                                    AnalyticOnNhd ℂ H (Metric.ball 0 (ρ ^ m)) →
                                                      (∀ w ∈ Metric.ball 0 ρ, f w = w ^ r * e w * H (w ^ m)) →
                                                        Set.EqOn H F (Metric.ball 0 (ρ ^ m))

ComplexGeometry.cyclic_translation_ramification : ∀ (Λ : Submodule ℤ ℂ) [inst : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ],
  ∀ t ∉ Λ,
    t + t ∈ Λ →
      ∃ A,
        (∀ (z w : ℂ), Multiplicative.ofAdd 1 • (z, Λ.mkQ w) = (-z, Λ.mkQ (w + t))) ∧
          ∃ X top c q p,
            IsQuotientCoveringMap q (Multiplicative (ZMod 2)) ∧
              ComplexGeometry.Hol (prodChartedSpace ℂ ℂ ℂ (ℂ ⧸ Λ)) c.charts q ∧
                ComplexGeometry.Hol c.charts inferInstance p ∧
                  (∀ (z : ℂ) (w : ℂ ⧸ Λ), p (q (z, w)) = z ^ 2) ∧
                    ¬Manifold.IsSubmersionAt (modelWithCornersSelf ℂ (ℂ × ℂ)) (modelWithCornersSelf ℂ ℂ) 1 p (q (0, 0))

ComplexGeometry.differentialRatio : {X : Type uX} →
  [inst : TopologicalSpace X] →
    [T2Space X] →
      [SecondCountableTopology X] →
        [ConnectedSpace X] →
          (a : ComplexGeometry.Atlas ℂ X) →
            (f g : X → ℂ) →
              ComplexGeometry.CurveMeromorphic a f → ComplexGeometry.CurveMeromorphic a g → (∃ x y, g x ≠ g y) → X → ℂ

ComplexGeometry.differentialRatio_exists_unique : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f g : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    ComplexGeometry.CurveMeromorphic a g → (∃ x y, g x ≠ g y) → ∃! K, ComplexGeometry.DifferentialRatio a f g K

ComplexGeometry.differentialRatio_mobius : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f g K : X → ℂ),
  ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f →
    ComplexGeometry.CurveMeromorphic a g →
      ComplexGeometry.DifferentialRatio a f g K →
        ∀ (e : X ≃ₜ X),
          ComplexGeometry.Bihol a.charts a.charts e →
            ∀ (A B C D : ℂ),
              A * D - B * C ≠ 0 →
                (∀ (x : X), C * f x + D ≠ 0) →
                  (∀ (x : X), f (e x) = (A * f x + B) / (C * f x + D)) →
                    (∀ (x : X), g (e x) = g x) → ∀ (x : X), K (e x) = (A * D - B * C) / (C * f x + D) ^ 2 * K x

ComplexGeometry.differentialRatio_order : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f g K : X → ℂ),
  ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f →
    ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts g →
      ComplexGeometry.DifferentialRatio a f g K →
        ∀ (x : X) (b c : ℕ),
          0 < b →
            0 < c →
              ComplexGeometry.curveMultiplicity a { charts := ComplexGeometry.complexCharts, manifold := ⋯ } f x = ↑b →
                ComplexGeometry.curveMultiplicity a { charts := ComplexGeometry.complexCharts, manifold := ⋯ } g x =
                    ↑c →
                  ComplexGeometry.curveMeromorphicOrder a K x = ↑↑b - ↑↑c

ComplexGeometry.differentialRatio_spec : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (f g : X → ℂ) (hf : ComplexGeometry.CurveMeromorphic a f)
  (hg : ComplexGeometry.CurveMeromorphic a g) (hgn : ∃ x y, g x ≠ g y),
  ComplexGeometry.DifferentialRatio a f g (ComplexGeometry.differentialRatio a f g hf hg hgn)

ComplexGeometry.divisorDivision_germ : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (s : ComplexGeometry.MeromorphicLineSection L) (U : TopologicalSpace.Opens X) (f : ComplexGeometry.LineSectionOn L U)
  (i : ι),
  ∀ x ∈ U,
    x ∈ L.domain i →
      ((ComplexGeometry.divisorMultiplication L s U).symm f).value =ᶠ[nhdsWithin x {x}ᶜ] fun y =>
        f.coefficient i y / s.coefficient i y

ComplexGeometry.divisorMultiplication : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        (L : ComplexGeometry.LineTransition a ι) →
          (s : ComplexGeometry.MeromorphicLineSection L) →
            [inst_1 : T2Space X] →
              [inst_2 : SecondCountableTopology X] →
                [inst_3 : ConnectedSpace X] →
                  (U : TopologicalSpace.Opens X) →
                    ComplexGeometry.DivisorSection (ComplexGeometry.lineSectionDivisor L s) U ≃
                      ComplexGeometry.LineSectionOn L U

ComplexGeometry.divisorMultiplication_germ : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (s : ComplexGeometry.MeromorphicLineSection L) (U : TopologicalSpace.Opens X)
  (f : ComplexGeometry.DivisorSection (ComplexGeometry.lineSectionDivisor L s) U) (i : ι),
  ∀ x ∈ U,
    x ∈ L.domain i →
      ((ComplexGeometry.divisorMultiplication L s U) f).coefficient i =ᶠ[nhdsWithin x {x}ᶜ] fun y =>
        f.value y * s.coefficient i y

ComplexGeometry.divisorMultiplication_natural : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (s : ComplexGeometry.MeromorphicLineSection L) (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
  (f : ComplexGeometry.DivisorSection (ComplexGeometry.lineSectionDivisor L s) U),
  (ComplexGeometry.divisorMultiplication L s V)
      (ComplexGeometry.divisorSectionRestrict (ComplexGeometry.lineSectionDivisor L s) U V hVU f) =
    ComplexGeometry.lineSectionRestrict L U V hVU ((ComplexGeometry.divisorMultiplication L s U) f)

ComplexGeometry.divisorSectionRestrict : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      [T2Space X] →
        [SecondCountableTopology X] →
          [ConnectedSpace X] →
            (D : X → ℤ) →
              (U V : TopologicalSpace.Opens X) →
                V ≤ U → ComplexGeometry.DivisorSection D U → ComplexGeometry.DivisorSection D V

ComplexGeometry.divisorSectionRestrict_value : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} (D : X → ℤ) (U V : TopologicalSpace.Opens X) (hVU : V ≤ U)
  (f : ComplexGeometry.DivisorSection D U),
  ∀ x ∈ V, (ComplexGeometry.divisorSectionRestrict D U V hVU f).value x = f.value x

ComplexGeometry.equivariantPlaneMap_fixed : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.FlatLinearData a W G) (r : ℕ)
  (f : B → ComplexGeometry.RankPlane r W),
  ComplexGeometry.EquivariantPlaneMap D r f →
    ∀ (b : B) (g : ↥(MulAction.stabilizer G b)), Submodule.map ↑↑(D.linear ↑g) ↑(f b) = ↑(f b)

ComplexGeometry.equivariantVectorMap_fixed : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {a : ComplexGeometry.Atlas E B} {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.FlatLinearData a W G) (v : B → W),
  ComplexGeometry.EquivariantVectorMap D v → ∀ (b : B) (g : ↥(MulAction.stabilizer G b)), (D.linear ↑g) (v b) = v b

ComplexGeometry.extensionFibreHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                    [T2Space B] →
                                      [LocallyCompactSpace B] →
                                        [SecondCountableTopology B] →
                                          [inst_12 : FiniteDimensional ℂ E] →
                                            [inst_13 : FiniteDimensional ℝ V] →
                                              [inst_14 : DiscreteTopology ↥Λ] →
                                                [IsZLattice ℝ Λ] →
                                                  IsCancelSMul T (B × V) →
                                                    ProperlyDiscontinuousSMul T (B × V) →
                                                      (b : B) →
                                                        ComplexGeometry.ResidualLatticeFibre D Λ K b ≃ₜ
                                                          ComplexGeometry.ExtensionFibre D Λ K b

ComplexGeometry.extensionFibreHomeomorph_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V]
  [inst_9 : FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] {T : Type uT} [inst_12 : Group T] [inst_13 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) [inst_14 : DiscreteTopology ↥Λ]
  [inst_15 : IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ) (totalFree : IsCancelSMul T (B × V))
  (totalProper : ProperlyDiscontinuousSMul T (B × V)) (b : B) (v : V),
  ↑((ComplexGeometry.extensionFibreHomeomorph D Λ K totalFree totalProper b)
        (ComplexGeometry.residualLatticeMk D Λ K b v)) =
    ComplexGeometry.constantAffineMk D (b, v)

ComplexGeometry.extensionFibreTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → TopologicalSpace (ComplexGeometry.ExtensionFibre D Λ K b)

ComplexGeometry.extensionFibre_complex : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V]
  [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W]
  [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F]
  [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG}
  [inst_16 : Group G] [inst_17 : MulAction G B] {T : Type uT} [inst_18 : Group T] [inst_19 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) [inst_20 : DiscreteTopology ↥Λ]
  [inst_21 : IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ) (totalFree : IsCancelSMul T (B × V))
  (totalProper : ProperlyDiscontinuousSMul T (B × V)) (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) (b : B)
  [Finite ↥(MulAction.stabilizer G b)],
  ∃ c d,
    ComplexGeometry.Bihol d.charts c.charts (ComplexGeometry.extensionFibreHomeomorph D Λ K totalFree totalProper b) ∧
      ComplexGeometry.Hol c.charts (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts
          Subtype.val ∧
        ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts d.charts
            (Quotient.mk (MulAction.orbitRel (↥(MulAction.stabilizer G b)) (V ⧸ Λ))) ∧
          CompactSpace (ComplexGeometry.ExtensionFibre D Λ K b)

ComplexGeometry.extensionFibre_no_stabilizer : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E]
  {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V]
  {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W]
  {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G]
  [inst_17 : MulAction G B] {T : Type uT} [inst_18 : Group T] [inst_19 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) [inst_20 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (K : ComplexGeometry.ExactLatticeExtension D Λ),
  IsCancelSMul T (B × V) →
    ProperlyDiscontinuousSMul T (B × V) →
      ∀ (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
        (∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
          ∀ (b : B),
            MulAction.stabilizer G b = ⊥ →
              ∃ e,
                (∀ (v : V), ↑(e (Λ.mkQ v)) = ComplexGeometry.constantAffineMk D (b, v)) ∧
                  ∃ c, ComplexGeometry.Bihol (ComplexGeometry.fibreTorusAtlas P Λ b).charts c.charts e

ComplexGeometry.extensionProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      ComplexGeometry.ExactLatticeExtension D Λ →
                                        ComplexGeometry.ConstantAffineQuotient D → MulAction.orbitRel.Quotient G B

ComplexGeometry.extensionProjection_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G]
  [inst_8 : MulAction G B] {T : Type uT} [inst_9 : Group T] [inst_10 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) (K : ComplexGeometry.ExactLatticeExtension D Λ)
  (b : B) (v : V), ComplexGeometry.extensionProjection D Λ K (ComplexGeometry.constantAffineMk D (b, v)) = ⟦b⟧

ComplexGeometry.extension_lattice_invariant : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G] [inst_8 : MulAction G B]
  {T : Type uT} [inst_9 : Group T] [inst_10 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T)
  (Λ : Submodule ℤ V) (K : ComplexGeometry.ExactLatticeExtension D Λ) (g : T) (v : V), v ∈ Λ ↔ (D.linear g) v ∈ Λ

ComplexGeometry.fibreAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  B →
                                    [FiniteDimensional ℂ E] →
                                      [FiniteDimensional ℝ V] →
                                        [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F V

ComplexGeometry.fibreAtlas_id_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (P P' : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B),
  P.plane b = P'.plane b →
    ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreAtlas P' b).charts id

ComplexGeometry.fibreJ : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                [fdV : FiniteDimensional ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        [fdW : FiniteDimensional ℂ W] →
                          {F : Type uF} →
                            [inst_7 : NormedAddCommGroup F] →
                              [inst_8 : NormedSpace ℂ F] →
                                {a : ComplexGeometry.Atlas E B} →
                                  {R : ComplexGeometry.RealForm V W} →
                                    ComplexGeometry.HolomorphicPeriodFamily F a R → B → V →L[ℝ] V

ComplexGeometry.fibreJ_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth a.charts inferInstance (ComplexGeometry.fibreJ P)

ComplexGeometry.fibreOrbitRel : {G : Type u} →
  [inst : Group G] →
    {X : Type v} → {B : Type w} → [MulAction G X] → [MulAction G B] → (p : X → B) → (s : B) → Setoid ↑(p ⁻¹' {s})

ComplexGeometry.fibreTorusAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      B →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F (V ⧸ Λ)

ComplexGeometry.fibreTorusAtlas_quotient : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ] (b : B),
  (ComplexGeometry.fibreTorusAtlas P Λ b).charts = CoveringQuotient.chartedSpace ⋯

ComplexGeometry.fibreTorus_cover_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ] (b : B),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreTorusAtlas P Λ b).charts ⇑Λ.mkQ

ComplexGeometry.fibre_translation_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B) (t : V),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreAtlas P b).charts fun x => t + x

ComplexGeometry.fibre_uniformization : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B] {E : Type uE}
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (Q : ComplexGeometry.QuotientFrame P) (b : B)
  (hb : b ∈ Q.domain),
  ∃ e,
    ComplexGeometry.Bihol (ComplexGeometry.fibreTorusAtlas P Λ b).charts
        (DiscreteQuotient.chartedSpace (ComplexGeometry.frameLattice P Λ Q b hb)) e ∧
      ∀ (x : V), e (Λ.mkQ x) = (ComplexGeometry.frameLattice P Λ Q b hb).mkQ ((Q.matrix b) (R.embed x))

ComplexGeometry.finite_stabilizers : ∀ {G : Type u} [inst : Group G] {Y : Type w} [inst_1 : TopologicalSpace Y] [inst_2 : MulAction G Y]
  [ProperlyDiscontinuousSMul G Y] (y : Y), (↑(MulAction.stabilizer G y)).Finite

ComplexGeometry.flatAssociatedAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        [T2Space B] →
                          [LocallyCompactSpace B] →
                            [SecondCountableTopology B] →
                              [FiniteDimensional ℂ E] →
                                [FiniteDimensional ℂ W] →
                                  [ContinuousConstSMul G B] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [IsCancelSMul G B] →
                                        [ProperlyDiscontinuousSMul G B] →
                                          ComplexGeometry.Atlas (E × W) (ComplexGeometry.FlatAssociated D)

ComplexGeometry.flatAssociatedAtlas_charts : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  (ComplexGeometry.flatAssociatedAtlas D).charts = CoveringQuotient.chartedSpace ⋯

ComplexGeometry.flatAssociatedMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) → B → W → ComplexGeometry.FlatAssociated D

ComplexGeometry.flatAssociatedProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          ComplexGeometry.FlatAssociated D → MulAction.orbitRel.Quotient G B

ComplexGeometry.flatAssociatedProjection_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.FlatLinearData a W G) (b : B) (w : W),
  ComplexGeometry.flatAssociatedProjection D (ComplexGeometry.flatAssociatedMk D b w) = ⟦b⟧

ComplexGeometry.flatAssociatedTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) → TopologicalSpace (ComplexGeometry.FlatAssociated D)

ComplexGeometry.flatAssociated_cover : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B}
  {G : Type uG} [inst_10 : Group G] [inst_11 : MulAction G B] [ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  IsQuotientCoveringMap (fun p => ComplexGeometry.flatAssociatedMk D p.1 p.2) G

ComplexGeometry.flatAssociated_topology : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  T2Space (ComplexGeometry.FlatAssociated D) ∧
    SecondCountableTopology (ComplexGeometry.FlatAssociated D) ∧
      ComplexGeometry.Hol (ComplexGeometry.flatAssociatedAtlas D).charts (ComplexGeometry.flatBaseAtlas D).charts
        (ComplexGeometry.flatAssociatedProjection D)

ComplexGeometry.flatBaseAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      ComplexGeometry.Atlas E (MulAction.orbitRel.Quotient G B)

ComplexGeometry.flatLocalChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        [T2Space B] →
                          [LocallyCompactSpace B] →
                            [SecondCountableTopology B] →
                              [FiniteDimensional ℂ E] →
                                [FiniteDimensional ℂ W] →
                                  [ContinuousConstSMul G B] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [IsCancelSMul G B] →
                                        [ProperlyDiscontinuousSMul G B] →
                                          B →
                                            OpenPartialHomeomorph (ComplexGeometry.FlatAssociated D)
                                              (MulAction.orbitRel.Quotient G B × W)

ComplexGeometry.flatLocalChart_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  ∀ q ∈ (ComplexGeometry.flatLocalLift D b₀).source,
    ∀ (w : W),
      ↑(ComplexGeometry.flatLocalChart D b₀)
            (ComplexGeometry.flatAssociatedMk D (↑(ComplexGeometry.flatLocalLift D b₀) q) w) =
          (q, w) ∧
        ↑(ComplexGeometry.flatLocalChart D b₀).symm (q, w) =
          ComplexGeometry.flatAssociatedMk D (↑(ComplexGeometry.flatLocalLift D b₀) q) w

ComplexGeometry.flatLocalChart_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  ComplexGeometry.HolOn (ComplexGeometry.flatAssociatedAtlas D).charts (ComplexGeometry.flatProductQuotientCharts D)
      (↑(ComplexGeometry.flatLocalChart D b₀)) (ComplexGeometry.flatLocalChart D b₀).source ∧
    ComplexGeometry.HolOn (ComplexGeometry.flatProductQuotientCharts D) (ComplexGeometry.flatAssociatedAtlas D).charts
      (↑(ComplexGeometry.flatLocalChart D b₀).symm) (ComplexGeometry.flatLocalChart D b₀).target

ComplexGeometry.flatLocalChart_source_target : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  (ComplexGeometry.flatLocalChart D b₀).source =
      ComplexGeometry.flatAssociatedProjection D ⁻¹' (ComplexGeometry.flatLocalLift D b₀).source ∧
    (ComplexGeometry.flatLocalChart D b₀).target = (ComplexGeometry.flatLocalLift D b₀).source ×ˢ Set.univ

ComplexGeometry.flatLocalChart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ b₁ : B),
  ∀ q ∈ (ComplexGeometry.flatLocalLift D b₀).source ∩ (ComplexGeometry.flatLocalLift D b₁).source,
    ∃ U,
      q ∈ U ∧
        ↑U ⊆ (ComplexGeometry.flatLocalLift D b₀).source ∩ (ComplexGeometry.flatLocalLift D b₁).source ∧
          ∃ g,
            ∀ q' ∈ U,
              ↑(ComplexGeometry.flatLocalLift D b₁) q' = g • ↑(ComplexGeometry.flatLocalLift D b₀) q' ∧
                ∀ (w : W),
                  ↑(ComplexGeometry.flatLocalChart D b₁) (↑(ComplexGeometry.flatLocalChart D b₀).symm (q', w)) =
                    (q', (D.linear g) w)

ComplexGeometry.flatLocalLift : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      B → OpenPartialHomeomorph (MulAction.orbitRel.Quotient G B) B

ComplexGeometry.flatPlaneMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) → B → ComplexGeometry.RankPlane r W → ComplexGeometry.FlatGrassmannAssociated D r

ComplexGeometry.flatPlaneProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) → ComplexGeometry.FlatGrassmannAssociated D r → MulAction.orbitRel.Quotient G B

ComplexGeometry.flatPlaneSectionEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) →
                            [T2Space B] →
                              [LocallyCompactSpace B] →
                                [SecondCountableTopology B] →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℂ W] →
                                      [ContinuousConstSMul G B] →
                                        [IsCancelSMul G B] →
                                          [ProperlyDiscontinuousSMul G B] →
                                            { f // ComplexGeometry.EquivariantPlaneMap D r f } ≃
                                              ComplexGeometry.FlatHolomorphicPlaneSection D r

ComplexGeometry.flatPlaneSectionEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_5 : Group G] [inst_6 : MulAction G B] (D : ComplexGeometry.FlatLinearData a W G) (r : ℕ) [inst_7 : T2Space B]
  [inst_8 : LocallyCompactSpace B] [inst_9 : SecondCountableTopology B] [inst_10 : FiniteDimensional ℂ E]
  [inst_11 : FiniteDimensional ℂ W] [inst_12 : ContinuousConstSMul G B] [inst_13 : IsCancelSMul G B]
  [inst_14 : ProperlyDiscontinuousSMul G B] (f : { f // ComplexGeometry.EquivariantPlaneMap D r f }) (b : B),
  ↑((ComplexGeometry.flatPlaneSectionEquiv D r) f) ⟦b⟧ = ComplexGeometry.flatPlaneMk D r b (↑f b)

ComplexGeometry.flatProductQuotientCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      ChartedSpace (E × W) (MulAction.orbitRel.Quotient G B × W)

ComplexGeometry.flatSectionEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [inst_1 : T2Space B] →
      [inst_2 : LocallyCompactSpace B] →
        [inst_3 : SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [inst_10 : ContinuousConstSMul G B] →
                                [inst_11 : FiniteDimensional ℂ E] →
                                  [inst_12 : FiniteDimensional ℂ W] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [inst_13 : IsCancelSMul G B] →
                                        [inst_14 : ProperlyDiscontinuousSMul G B] →
                                          { v // ComplexGeometry.EquivariantVectorMap D v } ≃
                                            ComplexGeometry.FlatHolomorphicSection D

ComplexGeometry.flatSectionEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B]
  [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E]
  [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G)
  (v : { v // ComplexGeometry.EquivariantVectorMap D v }) (b : B),
  ↑((ComplexGeometry.flatSectionEquiv D) v) ⟦b⟧ = ComplexGeometry.flatAssociatedMk D b (↑v b)

ComplexGeometry.frameAt : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_7 : NormedAddCommGroup W] →
                        [inst_8 : NormedSpace ℂ W] →
                          [FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_10 : NormedAddCommGroup F] →
                                [inst_11 : NormedSpace ℂ F] →
                                  [FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                          B → ComplexGeometry.QuotientFrame P

ComplexGeometry.frameChange : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q Q' : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ ↑Q.domain ∩ ↑Q'.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → F ≃L[ℂ] F

ComplexGeometry.frameChange_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q Q' : ComplexGeometry.QuotientFrame P) (b : B)
  (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain) (w : W),
  (ComplexGeometry.frameChange P Q Q' b hb) ((Q.matrix b) w) = (Q'.matrix b) w

ComplexGeometry.frameChange_cocycle : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q₀ Q₁ Q₂ : ComplexGeometry.QuotientFrame P) (b : B)
  (h₀ : b ∈ Q₀.domain) (h₁ : b ∈ Q₁.domain) (h₂ : b ∈ Q₂.domain),
  ↑(ComplexGeometry.frameChange P Q₁ Q₂ b ⋯) ∘SL ↑(ComplexGeometry.frameChange P Q₀ Q₁ b ⋯) =
    ↑(ComplexGeometry.frameChange P Q₀ Q₂ b ⋯)

ComplexGeometry.frameChange_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q Q' : ComplexGeometry.QuotientFrame P),
  ∃ C,
    ComplexGeometry.HolOn a.charts inferInstance C (↑Q.domain ∩ ↑Q'.domain) ∧
      ∀ (b : B) (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain), C b = ↑(ComplexGeometry.frameChange P Q Q' b hb)

ComplexGeometry.frameLattice : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [fdE : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  [fdV : FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_5 : NormedAddCommGroup W] →
                        [inst_6 : NormedSpace ℂ W] →
                          [fdW : FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_7 : NormedAddCommGroup F] →
                                [inst_8 : NormedSpace ℂ F] →
                                  [fdF : FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                          Submodule ℤ V →
                                            (Q : ComplexGeometry.QuotientFrame P) →
                                              (b : B) → b ∈ Q.domain → Submodule ℤ F

ComplexGeometry.frameLattice_discrete : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ]
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain),
  DiscreteTopology ↥(ComplexGeometry.frameLattice P Λ Q b hb)

ComplexGeometry.frameRealEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → V ≃L[ℝ] F

ComplexGeometry.frameRealEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain)
  (x : V), (ComplexGeometry.frameRealEquiv P Q b hb) x = (Q.matrix b) (R.embed x)

ComplexGeometry.free_base_projection_descent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B]
  {Λ : Submodule ℤ V} [inst_11 : T2Space B] [inst_12 : SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ]
  [inst_14 : IsZLattice ℝ Λ] (D : ComplexGeometry.AffineTorusData P Λ) {X : Type v} [inst_15 : TopologicalSpace X]
  (q : B × V ⧸ Λ → X) (hq : IsQuotientCoveringMap q G) {Y : Type w} [inst_16 : TopologicalSpace Y] (r : B → Y)
  (hr : IsQuotientCoveringMap r G),
  ∃ p,
    ComplexGeometry.Hol (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts
        (ComplexGeometry.quotientAtlas a hr ⋯).charts p ∧
      ComplexGeometry.Submersive (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts
          (ComplexGeometry.quotientAtlas a hr ⋯).charts p ∧
        (∀ (b : B) (x : V ⧸ Λ), p (q (b, x)) = r b) ∧ ∀ (b : B), ∃ e, ∀ (x : V ⧸ Λ), ↑(e x) = q (b, x)

ComplexGeometry.free_quotient_topology : ∀ {G : Type u} [inst : Group G] {M : Type v} [inst_1 : TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [inst_5 : MulAction G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [ProperlyDiscontinuousSMul G M],
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M)

ComplexGeometry.graphBlockExchange : (r : ℕ) → ComplexGeometry.GraphComplex r ≃L[ℂ] ComplexGeometry.GraphComplex r

ComplexGeometry.graphQuotient : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] Fin r → ℂ

ComplexGeometry.graphQuotient_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.graphQuotient Z) v = Z.mulVec v.1 + v.2

ComplexGeometry.graphQuotient_real : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphReal r),
  (ComplexGeometry.graphQuotient Z) ((ComplexGeometry.normalizedRealForm r).embed v) =
      ComplexGeometry.realGraphPeriod Z v ∧
    ComplexGeometry.realGraphPeriod Z v = ComplexGeometry.normalizedCoordinate r Z (v.2, v.1)

ComplexGeometry.holomorphic_inverse_chart : ∀ {f : ℂ → ℂ} {D : Set ℂ},
  IsOpen D →
    ContDiffOn ℂ 1 f D →
      ∀ {z₀ : ℂ},
        z₀ ∈ D → deriv f z₀ ≠ 0 → ∃ ψ, ↑ψ = f ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧ ContDiffOn ℂ 1 (↑ψ.symm) ψ.target

ComplexGeometry.holomorphic_real_smooth : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : Type uF}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F},
  ContDiff ℂ 1 f → ContDiff ℝ (↑⊤) f

ComplexGeometry.im_complexify : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {V' : Type w}
  [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V') (w : W),
  R'.im ((ComplexGeometry.complexify R R' A) w) = A (R.im w)

ComplexGeometry.imaginary_square_div : ∀ (t u : ℂ), t.im ≠ 0 → (u ^ 2 / t).im + (u / t).im ^ 2 / (t.im / Complex.normSq t) = u.im ^ 2 / t.im

ComplexGeometry.indefinite_rank_four : ComplexGeometry.HasInertia (fun v => v.1 0 ^ 2 - v.1 1 ^ 2 + v.2 0 ^ 2 - v.2 1 ^ 2) 2 2

ComplexGeometry.injective_frame_localQuotient : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} (D : TopologicalSpace.Opens B) (M : B → F →L[ℂ] W),
  ComplexGeometry.HolOn a.charts inferInstance M ↑D →
    (∀ z ∈ D, Function.Injective ⇑(M z)) →
      Module.finrank ℂ W = 2 * Module.finrank ℂ F →
        ∀ b₀ ∈ D,
          ∃ U,
            b₀ ∈ U ∧
              ↑U ⊆ ↑D ∧
                ∃ L,
                  ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
                    ∀ z ∈ U, Function.Surjective ⇑(L z) ∧ (↑(L z)).ker = (↑(M z)).range

ComplexGeometry.kernel_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (L : B → W →L[ℂ] F),
  ComplexGeometry.Hol a.charts inferInstance L →
    (∀ (b : B), Function.Surjective ⇑(L b)) →
      (∀ (b : B), IsCompl (↑(L b)).ker (ComplexGeometry.conjugate R (↑(L b)).ker)) →
        Module.finrank ℂ W = 2 * Module.finrank ℂ F → ∃ P, ∀ (b : B), P.plane b = (↑(L b)).ker

ComplexGeometry.latticeLinearMap : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (A : V →L[ℝ] V) → (∀ x ∈ Λ, A x ∈ Λ) → V ⧸ Λ →+ V ⧸ Λ

ComplexGeometry.latticeLinearMap_mk : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst : NormedAddCommGroup V] [inst_2 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_5 : NormedAddCommGroup F] [inst_6 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] (Λ : Submodule ℤ V)
  (A : V →L[ℝ] V) (hA : ∀ x ∈ Λ, A x ∈ Λ) (x : V), (ComplexGeometry.latticeLinearMap Λ A hA) (Λ.mkQ x) = Λ.mkQ (A x)

ComplexGeometry.latticeOrbitHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] → (Λ : Submodule ℤ V) → Quotient (ComplexGeometry.latticeOrbitRel Λ) ≃ₜ B × V ⧸ Λ

ComplexGeometry.latticeOrbitHomeomorph_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {V : Type uV} [inst_1 : NormedAddCommGroup V] (Λ : Submodule ℤ V) (b : B)
  (v : V), (ComplexGeometry.latticeOrbitHomeomorph Λ) ⟦(b, v)⟧ = (b, Λ.mkQ v)

ComplexGeometry.latticeOrbitRel : {B : Type uB} → {V : Type uV} → [inst : AddCommGroup V] → Submodule ℤ V → Setoid (B × V)

ComplexGeometry.lattice_chart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ]
  (Q Q' : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain) (x : V) (ell : ↥Λ),
  (Q'.matrix b) (R.embed (x + ↑ell)) =
    (ComplexGeometry.frameChange P Q Q' b hb) ((Q.matrix b) (R.embed x)) + (Q'.matrix b) (R.embed ↑ell)

ComplexGeometry.lineSectionDivisor : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        [T2Space X] →
          [SecondCountableTopology X] →
            [ConnectedSpace X] →
              (L : ComplexGeometry.LineTransition a ι) → ComplexGeometry.MeromorphicLineSection L → X → ℤ

ComplexGeometry.lineSectionDivisor_frame : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (s : ComplexGeometry.MeromorphicLineSection L) (i : ι),
  ∀ x ∈ L.domain i,
    ComplexGeometry.curveMeromorphicOrder a (s.coefficient i) x = ↑(ComplexGeometry.lineSectionDivisor L s x)

ComplexGeometry.lineSectionDivisor_locallyFinite : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (s : ComplexGeometry.MeromorphicLineSection L), LocallyFinite fun x => {↑x}

ComplexGeometry.lineSectionRestrict : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {a : ComplexGeometry.Atlas ℂ X} →
      {ι : Type uI} →
        (L : ComplexGeometry.LineTransition a ι) →
          [T2Space X] →
            [SecondCountableTopology X] →
              [ConnectedSpace X] →
                (U V : TopologicalSpace.Opens X) →
                  V ≤ U → ComplexGeometry.LineSectionOn L U → ComplexGeometry.LineSectionOn L V

ComplexGeometry.lineSectionRestrict_coefficient : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] {a : ComplexGeometry.Atlas ℂ X} {ι : Type uI} (L : ComplexGeometry.LineTransition a ι)
  (U V : TopologicalSpace.Opens X) (hVU : V ≤ U) (f : ComplexGeometry.LineSectionOn L U) (i : ι),
  ∀ x ∈ V, x ∈ L.domain i → (ComplexGeometry.lineSectionRestrict L U V hVU f).coefficient i x = f.coefficient i x

ComplexGeometry.linear_covariance : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (Q : ComplexGeometry.QuotientFrame P) (Q' : ComplexGeometry.QuotientFrame P'),
          ∃ C, ComplexGeometry.HolOn a.charts ⋯ C ⋯ ∧ ∀ (b : B), ⋯

ComplexGeometry.localOrbitRel : {S : Type v} → (G : Type u) → [inst : Group G] → [MulAction G S] → (U : Set S) → Setoid ↑U

ComplexGeometry.logarithmic_differential_ratio : ∀ (a : ℤ),
  a ≠ 0 →
    ∀ (b : ℂ),
      b ≠ 0 →
        ∀ (u h : ℂ → ℂ),
          AnalyticAt ℂ u 0 →
            u 0 ≠ 0 →
              AnalyticAt ℂ h 0 →
                ∃ K,
                  MeromorphicNFAt K 0 ∧
                    meromorphicOrderAt K 0 = -↑a ∧
                      K =ᶠ[nhdsWithin 0 {0}ᶜ] fun z => (b / z + h z) / deriv (fun w => w ^ a * u w) z

ComplexGeometry.lowerAtlas : ComplexGeometry.Atlas ℂ ↥ComplexGeometry.LowerHalfPlane

ComplexGeometry.lowerFirst : ↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane

ComplexGeometry.lowerHalfPlaneOpen : TopologicalSpace.Opens ℂ

ComplexGeometry.lowerSecond : ↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane

ComplexGeometry.lowerToUpper : ↥ComplexGeometry.LowerHalfPlane ≃ₜ UpperHalfPlane

ComplexGeometry.lowerToUpper_biholomorphic : ComplexGeometry.Bihol ComplexGeometry.lowerAtlas.charts ComplexGeometry.upperAtlas.charts ComplexGeometry.lowerToUpper

ComplexGeometry.mem_conjugate : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W) (w : W),
  w ∈ ComplexGeometry.conjugate R P ↔ R.embed (R.re w) - Complex.I • R.embed (R.im w) ∈ P

ComplexGeometry.mem_frameAt_domain : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B), b ∈ (ComplexGeometry.frameAt P b).domain

ComplexGeometry.mem_negativePlane : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) (J : ComplexGeometry.ComplexStructure) (w : W),
  w ∈ ComplexGeometry.negativePlane R J ↔ R.embed (↑J (R.re w)) + Complex.I • R.embed (↑J (R.im w)) = -Complex.I • w

ComplexGeometry.minimum_of_divergence : ∀ {K : Type u} [inst : TopologicalSpace K] [CompactSpace K] [T2Space K] (D : Set K),
  D.Finite →
    D.Nonempty →
      Dᶜ.Nonempty →
        ∀ (f : { x // x ∉ D } → ℝ),
          Continuous f →
            (∀ (A : ℝ), ∃ V, IsOpen V ∧ D ⊆ V ∧ ∀ (x : { x // x ∉ D }), ↑x ∈ V → A < f x) →
              ∃ x,
                (∀ (y : { x // x ∉ D }), f x ≤ f y) ∧ ∀ (c : ℂ), (∀ (y : { x // x ∉ D }), 0 < f y + c.im) ↔ -f x < c.im

ComplexGeometry.modularBranchedCover : ComplexGeometry.CurveBranchedCover ComplexGeometry.lowerAtlas { charts := ComplexGeometry.complexCharts, manifold := ⋯ }

ComplexGeometry.modularBranchedCover_map : ComplexGeometry.modularBranchedCover.map = ComplexGeometry.modularCoordinate ∧
  ComplexGeometry.modularBranchedCover.branchValues = {0, 1}

ComplexGeometry.modularCoordinate : ↥ComplexGeometry.LowerHalfPlane → ℂ

ComplexGeometry.modularCoordinate_holomorphic : ComplexGeometry.Hol ComplexGeometry.lowerAtlas.charts ComplexGeometry.complexCharts ComplexGeometry.modularCoordinate

ComplexGeometry.modularCoordinate_normalized : ComplexGeometry.modularCoordinate ComplexGeometry.modularFirstPoint = 0 ∧
  ComplexGeometry.modularCoordinate ComplexGeometry.modularSecondPoint = 1 ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularFirstPoint =
        3 ∧
      ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularSecondPoint =
        2

ComplexGeometry.modularCoordinate_primitive_pole : ∃ ε Y,
  0 < ε ∧
    ∃ u,
      AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
        u 0 ≠ 0 ∧
          ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
            (↑z).im < -Y →
              ComplexGeometry.modularCoordinate z ^ (-1) =
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑z) * u (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑z))

ComplexGeometry.modularFirstPoint : ↥ComplexGeometry.LowerHalfPlane

ComplexGeometry.modularReflectionS : ℂ → ℂ

ComplexGeometry.modularReflectionU : ℂ → ℂ

ComplexGeometry.modularReflectionV : ℂ → ℂ

ComplexGeometry.modularSecondPoint : ↥ComplexGeometry.LowerHalfPlane

ComplexGeometry.modularTriangle : ComplexGeometry.ReflectedTriangle (↥ComplexGeometry.ModularLowerGroup) 3 2

ComplexGeometry.modularTriangle_chamber : ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
  ComplexGeometry.lowerToUpper z ∈ ComplexGeometry.modularTriangle.chamber ↔ 0 < (↑z).re ∧ (↑z).re < 1 / 2 ∧ 1 < ‖↑z‖

ComplexGeometry.modularTriangle_marking : ComplexGeometry.modularTriangle.p₁ = ComplexGeometry.lowerToUpper ComplexGeometry.modularFirstPoint ∧
  ComplexGeometry.modularTriangle.p₂ = ComplexGeometry.lowerToUpper ComplexGeometry.modularSecondPoint ∧
    ↑ComplexGeometry.modularTriangle.g₁ = ComplexGeometry.lowerFirst ∧
      ↑ComplexGeometry.modularTriangle.g₂ = ComplexGeometry.lowerSecond

ComplexGeometry.modularUpperAction : MulAction (↥ComplexGeometry.ModularLowerGroup) UpperHalfPlane

ComplexGeometry.modular_reflection_products : ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
  ↑(ComplexGeometry.lowerFirst z) = ComplexGeometry.modularReflectionU (ComplexGeometry.modularReflectionS ↑z) ∧
    ↑(ComplexGeometry.lowerSecond z) = ComplexGeometry.modularReflectionS (ComplexGeometry.modularReflectionV ↑z) ∧
      ↑(ComplexGeometry.lowerToUpper.symm
              ((ComplexGeometry.modularTriangle.reflection 0) (ComplexGeometry.lowerToUpper z))) =
          ComplexGeometry.modularReflectionU ↑z ∧
        ↑(ComplexGeometry.lowerToUpper.symm
                ((ComplexGeometry.modularTriangle.reflection 1) (ComplexGeometry.lowerToUpper z))) =
            ComplexGeometry.modularReflectionS ↑z ∧
          ↑(ComplexGeometry.lowerToUpper.symm
                ((ComplexGeometry.modularTriangle.reflection 2) (ComplexGeometry.lowerToUpper z))) =
            ComplexGeometry.modularReflectionV ↑z

ComplexGeometry.negativeOne_cousin_unique : ∀ {ι : Type u} {U : ι → Set ℂ},
  (∀ (i : ι), IsOpen (U i)) →
    (∀ (z : ℂ), ∃ i, z ∈ U i) →
      ∀ {h : ι → ι → ℂ → ℂ} (i₀ : ι) {R : ℝ},
        0 < R →
          (Metric.ball 0 R)ᶜ ⊆ U i₀ →
            ∀ (s t : HolomorphicCousin.NegativeOneCocycleSolution U h i₀ R),
              (∀ (i : ι), Set.EqOn (s.localPart i) (t.localPart i) (U i)) ∧
                Set.EqOn s.infinityPart t.infinityPart (Metric.ball 0 R⁻¹)

ComplexGeometry.negativePlane : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ComplexGeometry.ComplexStructure → Submodule ℂ W

ComplexGeometry.negativePlane_equiv : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : { P // IsCompl P (ComplexGeometry.conjugate R P) }),
  ComplexGeometry.negativePlane R ((ComplexGeometry.planeComplexStructureEquiv R) P) = ↑P

ComplexGeometry.normalizedComplexSymplecticForm : (n : ℕ) → (Fin n → ℂ) × (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) →ₗ[ℂ] ℂ

ComplexGeometry.normalizedComplexSymplecticForm_apply : ∀ (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)),
  ((ComplexGeometry.normalizedComplexSymplecticForm n) u) v = u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2

ComplexGeometry.normalizedComplexSymplecticForm_real : ∀ (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
  ((ComplexGeometry.normalizedComplexSymplecticForm n) ((ComplexGeometry.normalizedRealForm n).embed u))
      ((ComplexGeometry.normalizedRealForm n).embed v) =
    ↑(((ComplexGeometry.normalizedSymplecticForm n) u) v)

ComplexGeometry.normalizedCoordinate : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℂ

ComplexGeometry.normalizedMarkingMatrix : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ

ComplexGeometry.normalizedPeriodChange : (n : ℕ) →
  Matrix (Fin n) (Fin n) ℂ →
    Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ

ComplexGeometry.normalizedPlane : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ))

ComplexGeometry.normalizedPlaneJ : (n : ℕ) →
  (Z : Matrix (Fin n) (Fin n) ℂ) →
    IsUnit (Z.map Complex.im).det → (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)

ComplexGeometry.normalizedPlane_isotropic : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  Z.transpose = Z →
    ∀ u ∈ ComplexGeometry.normalizedPlane n Z,
      ∀ v ∈ ComplexGeometry.normalizedPlane n Z, ((ComplexGeometry.normalizedComplexSymplecticForm n) u) v = 0

ComplexGeometry.normalizedPlane_transverse : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    IsCompl (ComplexGeometry.normalizedPlane n Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm n) (ComplexGeometry.normalizedPlane n Z))

ComplexGeometry.normalizedQuotient : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] Fin n → ℂ

ComplexGeometry.normalizedQuotient_apply : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedQuotient n Z) w = w.1 + Z.mulVec w.2

ComplexGeometry.normalizedRealForm : (n : ℕ) → ComplexGeometry.RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ))

ComplexGeometry.normalizedRealForm_coordinates : ∀ (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ)) (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedRealForm n).embed u = (fun i => ↑(u.1 i), fun i => ↑(u.2 i)) ∧
    (ComplexGeometry.normalizedRealForm n).re w = (fun i => (w.1 i).re, fun i => (w.2 i).re) ∧
      (ComplexGeometry.normalizedRealForm n).im w = (fun i => (w.1 i).im, fun i => (w.2 i).im)

ComplexGeometry.normalizedSymplectic : (n : ℕ) → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ

ComplexGeometry.normalizedSymplecticForm : (n : ℕ) → (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] ℝ

ComplexGeometry.normalizedSymplecticForm_apply : ∀ (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
  ((ComplexGeometry.normalizedSymplecticForm n) u) v = ComplexGeometry.normalizedSymplectic n u v

ComplexGeometry.normalizedSymplectic_J_invariant : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  Z.transpose = Z →
    ∀ (hY : IsUnit (Z.map Complex.im).det) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
      ComplexGeometry.normalizedSymplectic n ((ComplexGeometry.normalizedPlaneJ n Z hY) u)
          ((ComplexGeometry.normalizedPlaneJ n Z hY) v) =
        ComplexGeometry.normalizedSymplectic n u v

ComplexGeometry.normalized_J_coordinates : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ),
  have X := Z.map Complex.re;
  have Y := Z.map Complex.im;
  (ComplexGeometry.normalizedPlaneJ n Z hY) (x, y) =
    (-Y.mulVec y - X.mulVec (Y⁻¹.mulVec (x + X.mulVec y)), Y⁻¹.mulVec (x + X.mulVec y))

ComplexGeometry.normalized_J_formula : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ),
  X.transpose = X →
    ∀ (x y : Fin n → ℝ),
      have a := x + X.mulVec y;
      have jx := -Y.mulVec y - X.mulVec (Y⁻¹.mulVec a);
      have jy := Y⁻¹.mulVec a;
      x ⬝ᵥ jy - jx ⬝ᵥ y = a ⬝ᵥ Y⁻¹.mulVec a + y ⬝ᵥ Y.mulVec y

ComplexGeometry.normalized_J_intertwines : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit (Z.map Complex.im).det) (u : (Fin n → ℝ) × (Fin n → ℝ)),
  (ComplexGeometry.normalizedQuotient n Z)
        ((ComplexGeometry.normalizedRealForm n).embed ((ComplexGeometry.normalizedPlaneJ n Z hY) u)) =
      Complex.I • (ComplexGeometry.normalizedQuotient n Z) ((ComplexGeometry.normalizedRealForm n).embed u) ∧
    ComplexGeometry.normalizedCoordinate n Z ((ComplexGeometry.normalizedPlaneJ n Z hY) u) =
      Complex.I • ComplexGeometry.normalizedCoordinate n Z u

ComplexGeometry.normalized_cousin_unique : ∀ {ι : Type u} {U : ι → Set ℂ},
  (∀ (i : ι), IsOpen (U i)) →
    (∀ (z : ℂ), ∃ i, z ∈ U i) →
      ∀ {h : ι → ι → ℂ → ℂ} (i₀ : ι) {R : ℝ},
        0 < R →
          (Metric.ball 0 R)ᶜ ⊆ U i₀ →
            ∀ (s t : HolomorphicCousin.NormalizedCocycleSolution U h i₀ R),
              (∀ (i : ι), Set.EqOn (s.localPart i) (t.localPart i) (U i)) ∧
                Set.EqOn s.infinityPart t.infinityPart (Metric.ball 0 R⁻¹)

ComplexGeometry.normalized_frame_exists : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (b₀ : B),
  have n := Module.finrank ℂ F;
  ∃ e U,
    b₀ ∈ U ∧
      ∃ Z L,
        (∀ (i j : Fin n), ComplexGeometry.HolOn a.charts inferInstance (fun b => Z b i j) ↑U) ∧
          ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
            Z b₀ = Complex.I • 1 ∧
              ∀ b ∈ U,
                (↑(L b)).ker = P.plane b ∧
                  IsUnit ((Z b).map Complex.im).det ∧
                    ∀ (x y : Fin n → ℝ),
                      (L b) (R.embed (e.symm (x, y))) = (fun i => ↑(x i)) + (Z b).mulVec fun i => ↑(y i)

ComplexGeometry.normalized_inverse : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    ∀ (w : Fin n → ℂ),
      have X := Z.map Complex.re;
      have Y := Z.map Complex.im;
      have y := Y⁻¹.mulVec fun i => (w i).im;
      have x := (fun i => (w i).re) - X.mulVec y;
      ((fun i => ↑(x i)) + Z.mulVec fun i => ↑(y i)) = w

ComplexGeometry.normalized_inverse_left : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    ∀ (x y : Fin n → ℝ),
      have w := (fun i => ↑(x i)) + Z.mulVec fun i => ↑(y i);
      ((Z.map Complex.im)⁻¹.mulVec fun i => (w i).im) = y ∧ (fun i => (w i).re) - (Z.map Complex.re).mulVec y = x

ComplexGeometry.normalized_marking_change : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (A B C D : Matrix (Fin n) (Fin n) ℝ),
  IsUnit (A.map Complex.ofReal + Z * C.map Complex.ofReal).det →
    have M := A.map Complex.ofReal + Z * C.map Complex.ofReal;
    have N := B.map Complex.ofReal + Z * D.map Complex.ofReal;
    M * (M⁻¹ * N) = N

ComplexGeometry.normalized_marking_coordinates : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (A B C D : Matrix (Fin n) (Fin n) ℝ),
  IsUnit (ComplexGeometry.normalizedMarkingMatrix n Z A C).det →
    ∀ (x y x' y' : Fin n → ℝ),
      x = A.mulVec x' + B.mulVec y' →
        y = C.mulVec x' + D.mulVec y' →
          ComplexGeometry.normalizedPeriodChange n Z A B C D =
              (A.map Complex.ofReal + Z * C.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal + Z * D.map Complex.ofReal) ∧
            ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n Z A B C D) (x', y') =
              (ComplexGeometry.normalizedMarkingMatrix n Z A C)⁻¹.mulVec
                (ComplexGeometry.normalizedCoordinate n Z (x, y))

ComplexGeometry.normalized_marking_frameChange : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (n : ℕ)
  (P : ComplexGeometry.HolomorphicPeriodFamily (Fin n → ℂ) a R) (Q Q' : ComplexGeometry.QuotientFrame P)
  (s s' : V ≃L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) (Z : B → Matrix (Fin n) (Fin n) ℂ) (A B₀ C D : Matrix (Fin n) (Fin n) ℝ),
  (∀ (v : V), (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧ (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2) →
    (∀ b ∈ Q.domain, ∀ (v : V), (Q.matrix b) (R.embed v) = ComplexGeometry.normalizedCoordinate n (Z b) (s v)) →
      (∀ b ∈ Q'.domain,
          ∀ (v : V),
            (Q'.matrix b) (R.embed v) =
              ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n (Z b) A B₀ C D) (s' v)) →
        ∀ (b : B) (hb : b ∈ Q.domain ∧ b ∈ Q'.domain),
          IsUnit (ComplexGeometry.normalizedMarkingMatrix n (Z b) A C).det →
            ∀ (w : Fin n → ℂ),
              (ComplexGeometry.frameChange P Q Q' b hb) w =
                (ComplexGeometry.normalizedMarkingMatrix n (Z b) A C)⁻¹.mulVec w

ComplexGeometry.normalized_marking_periodChart : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (n : ℕ)
  (P : ComplexGeometry.HolomorphicPeriodFamily (Fin n → ℂ) a R) (Q Q' : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (he' : e.source ⊆ ↑Q'.domain)
  (s s' : V ≃L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) (Z : B → Matrix (Fin n) (Fin n) ℂ) (A B₀ C D : Matrix (Fin n) (Fin n) ℝ),
  (∀ (v : V), (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧ (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2) →
    (∀ b ∈ Q.domain, ∀ (v : V), (Q.matrix b) (R.embed v) = ComplexGeometry.normalizedCoordinate n (Z b) (s v)) →
      (∀ b ∈ Q'.domain,
          ∀ (v : V),
            (Q'.matrix b) (R.embed v) =
              ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n (Z b) A B₀ C D) (s' v)) →
        ∀ z ∈ e.target,
          IsUnit (ComplexGeometry.normalizedMarkingMatrix n (Z (↑e.symm z)) A C).det →
            ∀ (w : Fin n → ℂ),
              ↑(ComplexGeometry.periodChart P Q' e he') (↑(ComplexGeometry.periodChart P Q e he).symm (z, w)) =
                (z, (ComplexGeometry.normalizedMarkingMatrix n (Z (↑e.symm z)) A C)⁻¹.mulVec w)

ComplexGeometry.normalized_period_form : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  (Z.map Complex.re).transpose = Z.map Complex.re →
    ∀ (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ),
      have X := Z.map Complex.re;
      have Y := Z.map Complex.im;
      ComplexGeometry.normalizedSymplectic n (x, y) ((ComplexGeometry.normalizedPlaneJ n Z hY) (x, y)) =
        (x + X.mulVec y) ⬝ᵥ Y⁻¹.mulVec (x + X.mulVec y) + y ⬝ᵥ Y.mulVec y

ComplexGeometry.normalized_period_indefinite : have Z := Matrix.diagonal fun i => if i = 0 then Complex.I else -Complex.I;
∃ (hY : IsUnit (Z.map Complex.im).det),
  ComplexGeometry.HasInertia
    (fun u => ComplexGeometry.normalizedSymplectic 2 u ((ComplexGeometry.normalizedPlaneJ 2 Z hY) u)) 2 2

ComplexGeometry.normalized_period_inertia : ∀ (n p q : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  (Z.map Complex.re).transpose = Z.map Complex.re →
    ∀ (hY : IsUnit (Z.map Complex.im).det),
      ComplexGeometry.HasInertia (fun y => y ⬝ᵥ (Z.map Complex.im).mulVec y) p q →
        ComplexGeometry.HasInertia
          (fun u => ComplexGeometry.normalizedSymplectic n u ((ComplexGeometry.normalizedPlaneJ n Z hY) u)) (2 * p)
          (2 * q)

ComplexGeometry.ofQuotientMatrices : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            (a : ComplexGeometry.Atlas E B) →
                              (R : ComplexGeometry.RealForm V W) →
                                ComplexGeometry.QuotientMatrixInput a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.HolomorphicPeriodFamily F a R

ComplexGeometry.ofQuotientMatrices_kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (D : ComplexGeometry.QuotientMatrixInput a R) (i : D.Index),
  ∀ b ∈ D.domain i, (ComplexGeometry.ofQuotientMatrices a R D).plane b = (↑(D.matrix i b)).ker

ComplexGeometry.orbitProjection : {G : Type u} →
  [inst : Group G] →
    {X : Type v} →
      {B : Type w} →
        [inst_1 : MulAction G X] →
          [inst_2 : MulAction G B] →
            (p : X → B) →
              (∀ (g : G) (x : X), p (g • x) = g • p x) →
                MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G B

ComplexGeometry.orbitProjection_mk : ∀ {G : Type u} [inst : Group G] {X : Type v} [TopologicalSpace X] {B : Type w} [TopologicalSpace B]
  [inst_3 : MulAction G X] [inst_4 : MulAction G B] (p : X → B) (he : ∀ (g : G) (x : X), p (g • x) = g • p x) (x : X),
  ComplexGeometry.orbitProjection p he ⟦x⟧ = ⟦p x⟧

ComplexGeometry.orbit_fibre_homeomorph : ∀ {G : Type u} [inst : Group G] {X : Type v} [inst_1 : TopologicalSpace X] {B : Type w} [TopologicalSpace B]
  [inst_3 : MulAction G X] [inst_4 : MulAction G B] (p : X → B) (he : ∀ (g : G) (x : X), p (g • x) = g • p x)
  [T2Space (MulAction.orbitRel.Quotient G X)] (s : B),
  IsCompact (p ⁻¹' {s}) → ∃ e, ∀ (x : ↑(p ⁻¹' {s})), ↑(e ⟦x⟧) = ⟦↑x⟧

ComplexGeometry.originalGraphAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.Atlas (E × (Fin r → ℂ)) (B × ComplexGeometry.GraphReal r)

ComplexGeometry.originalGraphAtlas_compatible : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Smooth (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts (ComplexGeometry.realProductCharts a)
      id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts
      id

ComplexGeometry.originalGraphAtlas_sections : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) (x : ComplexGeometry.GraphReal r),
  ComplexGeometry.Hol a.charts (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts fun b => (b, x)

ComplexGeometry.originalGraphCoordinate : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          (a : ComplexGeometry.Atlas E B) →
            {r : ℕ} →
              (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                  (∀ (b : B), IsUnit ((Z b).map Complex.im).det) → B × ComplexGeometry.GraphReal r ≃ₜ B × (Fin r → ℂ)

ComplexGeometry.originalGraphCoordinate_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Bihol (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts
    (ComplexGeometry.originalGraphProductCharts a r) (ComplexGeometry.originalGraphCoordinate a Z hZ hY)

ComplexGeometry.originalGraphCoordinate_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.originalGraphProductCharts a r)
      ⇑(ComplexGeometry.originalGraphCoordinate a Z hZ hY) ∧
    ComplexGeometry.Smooth (ComplexGeometry.originalGraphProductCharts a r) (ComplexGeometry.realProductCharts a)
      ⇑(ComplexGeometry.originalGraphCoordinate a Z hZ hY).symm

ComplexGeometry.originalGraphFamily : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.HolomorphicPeriodFamily (Fin r → ℂ) a (ComplexGeometry.normalizedRealForm r)

ComplexGeometry.originalGraphFamily_frame : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  (ComplexGeometry.Hol a.charts inferInstance fun b => ComplexGeometry.originalGraphFrame (Z b)) ∧
    ∀ (b : B),
      Function.Injective ⇑(ComplexGeometry.originalGraphFrame (Z b)) ∧
        (↑(ComplexGeometry.originalGraphFrame (Z b))).range = (ComplexGeometry.originalGraphFamily a Z hZ hY).plane b

ComplexGeometry.originalGraphFamily_plane : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) (b : B),
  (ComplexGeometry.originalGraphFamily a Z hZ hY).plane b = ComplexGeometry.originalGraphPlane (Z b)

ComplexGeometry.originalGraphFrame : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) →L[ℂ] ComplexGeometry.GraphComplex r

ComplexGeometry.originalGraphFrame_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ), (ComplexGeometry.originalGraphFrame Z) v = (v, -Z.mulVec v)

ComplexGeometry.originalGraphMatrixInput : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          (a : ComplexGeometry.Atlas E B) →
            {r : ℕ} →
              (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                  (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                    ComplexGeometry.QuotientMatrixInput a (ComplexGeometry.normalizedRealForm r)

ComplexGeometry.originalGraphPlane : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ (ComplexGeometry.GraphComplex r)

ComplexGeometry.originalGraphPlane_conjugate : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z) =
    ComplexGeometry.originalGraphPlane (Z.map ⇑(starRingEnd ℂ))

ComplexGeometry.originalGraphPlane_exchange : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.originalGraphPlane Z =
    Submodule.comap (↑↑(ComplexGeometry.graphBlockExchange r)) (ComplexGeometry.normalizedPlane r Z)

ComplexGeometry.originalGraphPlane_mem : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  v ∈ ComplexGeometry.originalGraphPlane Z ↔ v.2 = -Z.mulVec v.1

ComplexGeometry.originalGraphPlane_transverse_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.originalGraphPlane Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z)) ↔
    IsUnit (Z.map Complex.im).det

ComplexGeometry.originalGraphProductCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B → (r : ℕ) → ChartedSpace (E × (Fin r → ℂ)) (B × (Fin r → ℂ))

ComplexGeometry.originalGraphQuotientFrame : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.QuotientFrame (ComplexGeometry.originalGraphFamily a Z hZ hY)

ComplexGeometry.periodChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (e : OpenPartialHomeomorph B E) →
                                      e.source ⊆ ↑Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → OpenPartialHomeomorph (B × V) (E × F)

ComplexGeometry.periodChart_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (b : B) (x : V),
  ↑(ComplexGeometry.periodChart P Q e he) (b, x) = (↑e b, (Q.matrix b) (R.embed x))

ComplexGeometry.periodChart_real_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ContMDiffOn (modelWithCornersSelf ℝ (E × V)) (modelWithCornersSelf ℝ (E × F)) (↑⊤)
          (↑(ComplexGeometry.periodChart P Q e he)) (ComplexGeometry.periodChart P Q e he).source ∧
        ContMDiffOn (modelWithCornersSelf ℝ (E × F)) (modelWithCornersSelf ℝ (E × V)) (↑⊤)
          (↑(ComplexGeometry.periodChart P Q e he).symm) (ComplexGeometry.periodChart P Q e he).target

ComplexGeometry.periodChart_source_target : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  (ComplexGeometry.periodChart P Q e he).source = e.source ×ˢ Set.univ ∧
    (ComplexGeometry.periodChart P Q e he).target = e.target ×ˢ Set.univ

ComplexGeometry.periodChart_symm_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (z : E) (hz : z ∈ e.target) (w : F),
  ↑(ComplexGeometry.periodChart P Q e he).symm (z, w) =
    (↑e.symm z, (ComplexGeometry.frameRealEquiv P Q (↑e.symm z) ⋯).symm w)

ComplexGeometry.periodChart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q₀ Q₁ : ComplexGeometry.QuotientFrame P)
  (e₀ e₁ : OpenPartialHomeomorph B E) (h₀ : e₀.source ⊆ ↑Q₀.domain) (h₁ : e₁.source ⊆ ↑Q₁.domain) (z : E)
  (hz : z ∈ e₀.target) (hz₁ : ↑e₀.symm z ∈ e₁.source) (w : F),
  ↑(ComplexGeometry.periodChart P Q₁ e₁ h₁) (↑(ComplexGeometry.periodChart P Q₀ e₀ h₀).symm (z, w)) =
    (↑e₁ (↑e₀.symm z), (ComplexGeometry.frameChange P Q₀ Q₁ (↑e₀.symm z) ⋯) w)

ComplexGeometry.period_choice_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (P P' : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (b : B), P.plane b = P'.plane b) →
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts id ∧
      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P').charts (ComplexGeometry.vectorAtlas P).charts id

ComplexGeometry.period_form_inertia : ∀ (n p q : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ),
  IsUnit Y.det →
    ComplexGeometry.HasInertia (fun y => y ⬝ᵥ Y.mulVec y) p q →
      ComplexGeometry.HasInertia
        (fun v => (v.1 + X.mulVec v.2) ⬝ᵥ Y⁻¹.mulVec (v.1 + X.mulVec v.2) + v.2 ⬝ᵥ Y.mulVec v.2) (2 * p) (2 * q)

ComplexGeometry.planar_negativeOne_cousin : ∀ {ι : Type uI} {U : ι → Set ℂ},
  (∀ (i : ι), IsOpen (U i)) →
    (∀ (z : ℂ), ∃ i, z ∈ U i) →
      ∀ {h : ι → ι → ℂ → ℂ},
        (∀ (i j : ι), AnalyticOnNhd ℂ (h i j) (U i ∩ U j)) →
          (∀ (i j k : ι), ∀ z ∈ U i, z ∈ U j → z ∈ U k → h i j z + h j k z = h i k z) →
            ∀ (i₀ : ι) {R : ℝ},
              0 < R → (Metric.ball 0 R)ᶜ ⊆ U i₀ → Nonempty (HolomorphicCousin.NegativeOneCocycleSolution U h i₀ R)

ComplexGeometry.planar_normalized_cousin : ∀ {ι : Type uI} {U : ι → Set ℂ},
  (∀ (i : ι), IsOpen (U i)) →
    (∀ (z : ℂ), ∃ i, z ∈ U i) →
      ∀ {h : ι → ι → ℂ → ℂ},
        (∀ (i j : ι), AnalyticOnNhd ℂ (h i j) (U i ∩ U j)) →
          (∀ (i j k : ι), ∀ z ∈ U i, z ∈ U j → z ∈ U k → h i j z + h j k z = h i k z) →
            ∀ (i₀ : ι) {R : ℝ},
              0 < R → (Metric.ball 0 R)ᶜ ⊆ U i₀ → Nonempty (HolomorphicCousin.NormalizedCocycleSolution U h i₀ R)

ComplexGeometry.planeComplexStructureEquiv : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            (R : ComplexGeometry.RealForm V W) →
              [FiniteDimensional ℝ V] →
                [FiniteDimensional ℂ W] →
                  { P // IsCompl P (ComplexGeometry.conjugate R P) } ≃ ComplexGeometry.ComplexStructure

ComplexGeometry.plane_half_dimension : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W),
  IsCompl P (ComplexGeometry.conjugate R P) → Module.finrank ℝ V = 2 * Module.finrank ℂ ↥P

ComplexGeometry.powerSeries_descent : ∀ (m : ℕ),
  0 < m →
    ∀ (r : ℝ),
      0 < r →
        ∀ (f : ℂ → ℂ),
          DifferentiableOn ℂ f (Metric.ball 0 r) →
            (∀ (z : ℂ), z ^ m = 1 → ∀ w ∈ Metric.ball 0 r, f (z * w) = f w) →
              ∃ H, DifferentiableOn ℂ H (Metric.ball 0 (r ^ m)) ∧ ∀ z ∈ Metric.ball 0 r, f z = H (z ^ m)

ComplexGeometry.properlyDiscontinuous_of_compact_preimage : ∀ {G : Type u} [inst : Group G] {X : Type v} [inst_1 : TopologicalSpace X] {Y : Type w} [inst_2 : TopologicalSpace Y]
  [inst_3 : MulAction G X] [inst_4 : MulAction G Y] [ProperlyDiscontinuousSMul G X] (p : X → Y),
  Continuous p →
    Function.Surjective p →
      (∀ (g : G) (x : X), p (g • x) = g • p x) →
        (∀ (K : Set Y), IsCompact K → IsCompact (p ⁻¹' K)) → ProperlyDiscontinuousSMul G Y

ComplexGeometry.pullbackFamily : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {B' : Type u} →
                                  [inst_9 : TopologicalSpace B'] →
                                    {E' : Type v} →
                                      [inst_10 : NormedAddCommGroup E'] →
                                        [inst_11 : NormedSpace ℂ E'] →
                                          ComplexGeometry.HolomorphicPeriodFamily F a R →
                                            (a' : ComplexGeometry.Atlas E' B') →
                                              (f : B' → B) →
                                                ComplexGeometry.Hol a'.charts a.charts f →
                                                  ComplexGeometry.HolomorphicPeriodFamily F a' R

ComplexGeometry.pullbackFamily_plane : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (b : B'),
  (ComplexGeometry.pullbackFamily P a' f hf).plane b = P.plane (f b)

ComplexGeometry.pullbackTorusHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] →
        {B' : Type u} →
          [inst_2 : TopologicalSpace B'] →
            (f : B' → B) → (Λ : Submodule ℤ V) → Continuous f → B' × V ⧸ Λ ≃ₜ ComplexGeometry.PullbackTorus f Λ

ComplexGeometry.pullbackTorusHomeomorph_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E'] (f : B' → B)
  (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ] (hfc : Continuous f) (b : B') (x : V ⧸ Λ),
  ↑((ComplexGeometry.pullbackTorusHomeomorph f Λ hfc) (b, x)) = (b, f b, x)

ComplexGeometry.pullbackTorusTopology : {B : Type uB} →
  [TopologicalSpace B] →
    {V : Type uV} →
      [inst : NormedAddCommGroup V] →
        {B' : Type u} →
          [TopologicalSpace B'] →
            (f : B' → B) → (Λ : Submodule ℤ V) → TopologicalSpace (ComplexGeometry.PullbackTorus f Λ)

ComplexGeometry.pullbackTorus_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
  [inst_12 : DiscreteTopology ↥Λ],
  ∃ e,
    ComplexGeometry.Bihol (ComplexGeometry.torusAtlas (ComplexGeometry.pullbackFamily P a' f hf) Λ).charts
        (ComplexGeometry.pullbackTotalAtlas P a' f hf Λ).charts e ∧
      ∀ (b : B') (x : V ⧸ Λ), ↑(e (b, x)) = (b, f b, x)

ComplexGeometry.pullbackTotalAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                {B' : Type u} →
                                  [inst_9 : TopologicalSpace B'] →
                                    {E' : Type v} →
                                      [inst_10 : NormedAddCommGroup E'] →
                                        [inst_11 : NormedSpace ℂ E'] →
                                          ComplexGeometry.HolomorphicPeriodFamily F a R →
                                            (a' : ComplexGeometry.Atlas E' B') →
                                              (f : B' → B) →
                                                ComplexGeometry.Hol a'.charts a.charts f →
                                                  (Λ : Submodule ℤ V) →
                                                    [DiscreteTopology ↥Λ] →
                                                      [FiniteDimensional ℂ E] →
                                                        [FiniteDimensional ℝ V] →
                                                          [FiniteDimensional ℂ W] →
                                                            [FiniteDimensional ℂ F] →
                                                              [FiniteDimensional ℂ E'] →
                                                                ComplexGeometry.Atlas (E' × F)
                                                                  (ComplexGeometry.PullbackTorus f Λ)

ComplexGeometry.pullbackTotal_chart : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
  [inst_12 : DiscreteTopology ↥Λ] (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B' E'),
  e.source ⊆ f ⁻¹' ↑Q.domain →
    ComplexGeometry.HolOn a'.charts inferInstance (↑e) e.source →
      ComplexGeometry.HolOn inferInstance a'.charts (↑e.symm) e.target →
        ∀ b₀ ∈ e.source,
          ∀ (x₀ : V),
            have hq := ⋯;
            have l := CoveringQuotient.localInverse hq (b₀, x₀);
            ∃ c ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ (E' × F)) 1 (ComplexGeometry.PullbackTorus f Λ),
              ⟨(b₀, f b₀, Λ.mkQ x₀), ⋯⟩ ∈ c.source ∧
                ∀ (b : B') (x : V), b ∈ e.source → (b, x) ∈ ⋯.target → ⋯ ∈ ⋯ ∧ ⋯ = ⋯

ComplexGeometry.pullbackTotal_fst_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
  [inst_12 : DiscreteTopology ↥Λ],
  ComplexGeometry.Hol (ComplexGeometry.pullbackTotalAtlas P a' f hf Λ).charts a'.charts fun p => (↑p).1

ComplexGeometry.pullbackTotal_snd_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
  [inst_12 : DiscreteTopology ↥Λ],
  ComplexGeometry.Hol (ComplexGeometry.pullbackTotalAtlas P a' f hf Λ).charts (ComplexGeometry.torusAtlas P Λ).charts
    fun p => (↑p).2

ComplexGeometry.quotientAtlas : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type v} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type w} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q

ComplexGeometry.quotientAtlas_charts : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type u} [inst_2 : TopologicalSpace M]
  {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G] [inst_5 : MulAction G M]
  (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  (ComplexGeometry.quotientAtlas a hq hG).charts = CoveringQuotient.chartedSpace hq

ComplexGeometry.quotientAtlas_unique : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type u} [inst_2 : TopologicalSpace M]
  {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G] [inst_5 : MulAction G M]
  (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) (b : ComplexGeometry.Atlas E Q),
  ComplexGeometry.Hol a.charts b.charts q →
    (∀ (x : M),
        ComplexGeometry.HolOn b.charts a.charts (↑(CoveringQuotient.localInverse hq x))
          (CoveringQuotient.localInverse hq x).source) →
      ComplexGeometry.Hol b.charts (ComplexGeometry.quotientAtlas a hq hG).charts id ∧
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts id

ComplexGeometry.quotientBundleAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] →
                                          ComplexGeometry.Atlas (E × F) (ComplexGeometry.QuotientBundle P)

ComplexGeometry.quotientBundleChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (e : OpenPartialHomeomorph B E) →
                                      e.source ⊆ ↑Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] →
                                                OpenPartialHomeomorph (ComplexGeometry.QuotientBundle P) (E × F)

ComplexGeometry.quotientBundleChart_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ComplexGeometry.HolOn (ComplexGeometry.quotientBundleAtlas P).charts inferInstance
          (↑(ComplexGeometry.quotientBundleChart P Q e he)) (ComplexGeometry.quotientBundleChart P Q e he).source ∧
        ComplexGeometry.HolOn inferInstance (ComplexGeometry.quotientBundleAtlas P).charts
          (↑(ComplexGeometry.quotientBundleChart P Q e he).symm) (ComplexGeometry.quotientBundleChart P Q e he).target

ComplexGeometry.quotientBundleChart_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [inst_9 : FiniteDimensional ℂ W] {F : Type uF} [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F]
  [inst_12 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ∀ b ∈ e.source, ∀ (w : W), ↑(ComplexGeometry.quotientBundleChart P Q e he) ⟦(b, w)⟧ = (↑e b, (Q.matrix b) w)

ComplexGeometry.quotientBundleRel : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Setoid (B × W)

ComplexGeometry.quotient_hol_iff : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type u} [inst_2 : TopologicalSpace M]
  {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G] [inst_5 : MulAction G M]
  (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) {F : Type uF} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] {Y : Type uB} [inst_8 : TopologicalSpace Y] (b : ComplexGeometry.Atlas F Y) (f : Q → Y),
  ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts f ↔
    ComplexGeometry.Hol a.charts b.charts (f ∘ q)

ComplexGeometry.quotient_intertwines : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V),
  P.mkQ (R.embed (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) v)) = Complex.I • P.mkQ (R.embed v)

ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type u} [inst_2 : TopologicalSpace M]
  {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G] [inst_5 : MulAction G M]
  (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source

ComplexGeometry.quotient_separation : ∀ {G : Type u} [inst : Group G] {Y : Type w} [inst_1 : TopologicalSpace Y] [inst_2 : MulAction G Y]
  [ContinuousConstSMul G Y] [ProperlyDiscontinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y],
  T2Space (MulAction.orbitRel.Quotient G Y) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G Y)

ComplexGeometry.ramification_derivative : ∀ (m : ℕ),
  1 < m →
    deriv (fun z => z ^ m) 0 = 0 ∧
      ¬Manifold.IsSubmersionAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 (fun z => z ^ m) 0

ComplexGeometry.re_complexify : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {V' : Type w}
  [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V') (w : W),
  R'.re ((ComplexGeometry.complexify R R' A) w) = A (R.re w)

ComplexGeometry.realGraphInverse : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) → (Fin r → ℝ) × (Fin r → ℝ)

ComplexGeometry.realGraphInverse_left : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsUnit (Z.map Complex.im).det →
    Function.LeftInverse (ComplexGeometry.realGraphInverse Z) (ComplexGeometry.realGraphPeriod Z)

ComplexGeometry.realGraphInverse_right : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsUnit (Z.map Complex.im).det →
    Function.RightInverse (ComplexGeometry.realGraphInverse Z) (ComplexGeometry.realGraphPeriod Z)

ComplexGeometry.realGraphPeriod : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℝ) × (Fin r → ℝ) → Fin r → ℂ

ComplexGeometry.realGraphPeriod_bijective_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  Function.Bijective (ComplexGeometry.realGraphPeriod Z) ↔ IsUnit (Z.map Complex.im).det

ComplexGeometry.realProductCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} → [inst_3 : NormedAddCommGroup V] → ComplexGeometry.Atlas E B → ChartedSpace (E × V) (B × V)

ComplexGeometry.realQuotientEquiv : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            (R : ComplexGeometry.RealForm V W) →
              (P : Submodule ℂ W) → IsCompl P (ComplexGeometry.conjugate R P) → V ≃ₗ[ℝ] W ⧸ P

ComplexGeometry.realQuotientEquiv_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W]
  [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W) [fdV : FiniteDimensional ℝ V]
  [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W) (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V),
  (ComplexGeometry.realQuotientEquiv R P hP) v = P.mkQ (R.embed v)

ComplexGeometry.real_bijective_kernel_period : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F] [FiniteDimensional ℂ F] (R : ComplexGeometry.RealForm V W)
  (L : W →L[ℂ] F),
  (Function.Bijective fun v => L (R.embed v)) →
    Function.Surjective ⇑L ∧
      IsCompl (↑L).ker (ComplexGeometry.conjugate R (↑L).ker) ∧ Module.finrank ℂ ↥(↑L).ker = Module.finrank ℂ F

ComplexGeometry.residualLatticeAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      ComplexGeometry.ExactLatticeExtension D Λ →
                                        (b : B) → MulAction (↥(MulAction.stabilizer G b)) (V ⧸ Λ)

ComplexGeometry.residualLatticeAction_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G]
  [inst_8 : MulAction G B] {T : Type uT} [inst_9 : Group T] [inst_10 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) (K : ComplexGeometry.ExactLatticeExtension D Λ)
  (b : B) (g : ↥(MulAction.stabilizer G b)) (lift : T),
  K.project lift = ↑g → ∀ (v : V), g • Λ.mkQ v = Λ.mkQ ((D.linear lift) v + D.shift lift)

ComplexGeometry.residualLatticeAction_free : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [inst_3 : FiniteDimensional ℂ E] {V : Type uV} [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V]
  [inst_6 : FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G]
  [inst_8 : MulAction G B] {T : Type uT} [inst_9 : Group T] [inst_10 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) (K : ComplexGeometry.ExactLatticeExtension D Λ),
  IsCancelSMul T (B × V) → ∀ (b : B), IsCancelSMul (↥(MulAction.stabilizer G b)) (V ⧸ Λ)

ComplexGeometry.residualLatticeAction_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  {E : Type uE} [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E]
  {V : Type uV} [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V]
  {W : Type uW} [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W]
  {F : Type uF} [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G]
  [inst_17 : MulAction G B] {T : Type uT} [inst_18 : Group T] [inst_19 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) [inst_20 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (K : ComplexGeometry.ExactLatticeExtension D Λ) (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (b : B) (g : ↥(MulAction.stabilizer G b)),
      ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts (ComplexGeometry.fibreTorusAtlas P Λ b).charts
        fun v => g • v

ComplexGeometry.residualLatticeFibreTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → TopologicalSpace (ComplexGeometry.ResidualLatticeFibre D Λ K b)

ComplexGeometry.residualLatticeMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → V → ComplexGeometry.ResidualLatticeFibre D Λ K b

ComplexGeometry.restrictedAtlas : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {B : Type uB} →
        [inst_2 : TopologicalSpace B] →
          ComplexGeometry.Atlas E B → (U : TopologicalSpace.Opens B) → ComplexGeometry.Atlas E ↥U

ComplexGeometry.restriction_holomorphic : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {B : Type uB} [inst_2 : TopologicalSpace B]
  (a : ComplexGeometry.Atlas E B) (U : TopologicalSpace.Opens B),
  ComplexGeometry.Hol (ComplexGeometry.restrictedAtlas a U).charts a.charts Subtype.val

ComplexGeometry.riemannSphereSecondCountable : SecondCountableTopology RiemannSphere

ComplexGeometry.rotationChart_exists : ∀ {S : Type v} [inst : TopologicalSpace S] [T2Space S] [SecondCountableTopology S] {G : Type u} [inst_3 : Group G]
  [inst_4 : MulAction G S] [ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S]
  (a : ComplexGeometry.Atlas ℂ S),
  (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
    ∀ (s : S) (u : OpenPartialHomeomorph S ℂ),
      s ∈ u.source →
        ↑u s = 0 →
          ComplexGeometry.HolOn a.charts inferInstance (↑u) u.source →
            ComplexGeometry.HolOn inferInstance a.charts (↑u.symm) u.target →
              Nonempty (ComplexGeometry.RotationChart a s u)

ComplexGeometry.rotationQuotient : {S : Type v} →
  [inst : TopologicalSpace S] →
    [T2Space S] →
      [SecondCountableTopology S] →
        {G : Type u} →
          [inst_3 : Group G] →
            [inst_4 : MulAction G S] →
              [ContinuousConstSMul G S] →
                [surfaceProper : ProperlyDiscontinuousSMul G S] →
                  (a : ComplexGeometry.Atlas ℂ S) →
                    {s : S} →
                      {u : OpenPartialHomeomorph S ℂ} →
                        (c : ComplexGeometry.RotationChart a s u) →
                          Quotient (ComplexGeometry.localOrbitRel G c.coordinate.source) ≃ₜ
                            ↑(Metric.ball 0 (c.radius ^ c.order))

ComplexGeometry.rotationQuotient_mk : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S) {s : S}
  {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) (p : ↑c.coordinate.source),
  ↑((ComplexGeometry.rotationQuotient a c) ⟦p⟧) = ↑c.coordinate ↑p ^ c.order

ComplexGeometry.saturated_coordinate : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S),
  (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
    ∀ {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u),
      (∀ (g : G),
          ∀ p ∈ (fun x => g • x) '' c.coordinate.source,
            ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧ = ↑c.coordinate (g⁻¹ • p) ^ c.order) ∧
        ComplexGeometry.HolOn a.charts inferInstance (fun p => ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧)
          (⋃ g, (fun x => g • x) '' c.coordinate.source)

ComplexGeometry.sphereAtlas : ComplexGeometry.Atlas ℂ RiemannSphere

ComplexGeometry.sphereFiniteCoordinate : RiemannSphere → ℂ

ComplexGeometry.sphereLine : ℤ → ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas Bool

ComplexGeometry.sphereLine_infinity_transition : ∀ (k : ℤ) (ξ : ℂ),
  ξ ≠ 0 → (ComplexGeometry.sphereLine k).change false true (RiemannSphere.infinityParametrization ξ) = ξ ^ (-k)

ComplexGeometry.sphereMap_meromorphic_coordinate : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (H : X → RiemannSphere),
  ComplexGeometry.Hol a.charts ComplexGeometry.sphereAtlas.charts H →
    (∃ x y, H x ≠ H y) → ComplexGeometry.CurveMeromorphic a (ComplexGeometry.sphereFiniteCoordinate ∘ H)

ComplexGeometry.spherePolynomialSection : (k : ℤ) →
  (p : Polynomial ℂ) →
    ComplexGeometry.PolynomialDegreeLE p k → ComplexGeometry.LineSection (ComplexGeometry.sphereLine k)

ComplexGeometry.spherePolynomialSection_finite : ∀ (k : ℤ) (p : Polynomial ℂ) (hp : ComplexGeometry.PolynomialDegreeLE p k) (z : ℂ),
  (ComplexGeometry.spherePolynomialSection k p hp).coefficient false ↑z = Polynomial.eval z p

ComplexGeometry.sphere_torsor_exists : ∀ {ι : Type uI} (k : ℤ),
  -1 ≤ k →
    ∀ (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
      (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine k)) (T : ComplexGeometry.AffineLineTorsor L),
      Nonempty (ComplexGeometry.TorsorSection T)

ComplexGeometry.sphere_torsor_negativeOne_unique : ∀ {ι : Type uI} (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
  (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine (-1))) (T : ComplexGeometry.AffineLineTorsor L)
  (s t : ComplexGeometry.TorsorSection T) (i : ι), Set.EqOn (s.coefficient i) (t.coefficient i) ↑(L.domain i)

ComplexGeometry.sphere_torsor_polynomial_freedom : ∀ {ι : Type uI} (k : ℤ),
  -1 ≤ k →
    ∀ (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
      (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine k)) (T : ComplexGeometry.AffineLineTorsor L)
      (s t : ComplexGeometry.TorsorSection T),
      ∃! p,
        ComplexGeometry.PolynomialDegreeLE p k ∧
          ∀ (i : ι) (z : ℂ),
            ↑z ∈ L.domain i → e.coefficient false i ↑z * (t.coefficient i ↑z - s.coefficient i ↑z) = Polynomial.eval z p

ComplexGeometry.sphere_torsor_translate : ∀ {ι : Type uI} (k : ℤ),
  -1 ≤ k →
    ∀ (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
      (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine k)) (T : ComplexGeometry.AffineLineTorsor L)
      (s : ComplexGeometry.TorsorSection T) (p : Polynomial ℂ),
      ComplexGeometry.PolynomialDegreeLE p k →
        ∃! t,
          ∀ (i : ι) (z : ℂ),
            ↑z ∈ L.domain i → e.coefficient false i ↑z * (t.coefficient i ↑z - s.coefficient i ↑z) = Polynomial.eval z p

ComplexGeometry.sphere_torsor_zero_constant : ∀ {ι : Type uI} (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
  (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine 0)) (T : ComplexGeometry.AffineLineTorsor L)
  (s t : ComplexGeometry.TorsorSection T),
  ∃! c,
    ∀ (i : ι),
      ∀ x ∈ L.domain i,
        ∀ (j : Bool),
          x ∈ (ComplexGeometry.sphereLine 0).domain j →
            e.coefficient j i x * (t.coefficient i x - s.coefficient i x) = c

ComplexGeometry.split_derivative : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E),
  e.source ⊆ ↑Q.domain →
    ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
      ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
        ∀ b ∈ e.source,
          ∀ (x : V) (v : E) (u : V),
            have φ := fun y => (y.1, (Q.matrix (↑e.symm y.1)) (R.embed y.2));
            (fderiv ℝ φ (↑e b, x)) (Complex.I • v, (ComplexGeometry.fibreJ P b) u) =
              Complex.I • (fderiv ℝ φ (↑e b, x)) (v, u)

ComplexGeometry.squareRoot_character_from_order : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (F G c : X → ℂ),
  ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts F →
    ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G →
      ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts c →
        (∀ (x : X), c x ≠ 0) →
          (∀ (x : X), F x ^ 2 = G x) →
            ∀ (e : X ≃ₜ X),
              ComplexGeometry.Bihol a.charts a.charts e →
                (∀ (x : X), G (e x) = c x ^ 2 * G x) →
                  ∀ (p : X),
                    e p = p →
                      ∀ (k : ℕ),
                        ComplexGeometry.curveMeromorphicOrder a F p = ↑k →
                          ∀ (chart : ComplexGeometry.CenteredCurveChart a p) (ζ : ℂ),
                            deriv (fun z => ↑chart.chart (e (↑chart.chart.symm z))) 0 = ζ →
                              c p = ζ ^ k → ∀ (x : X), F (e x) = c x * F x

ComplexGeometry.standardSymplectic : {r : ℕ} → (Fin r → ℂ) × (Fin r → ℂ) → (Fin r → ℂ) × (Fin r → ℂ) → ℂ

ComplexGeometry.surfaceOrbitChart : {S : Type v} →
  [inst : TopologicalSpace S] →
    [T2Space S] →
      [SecondCountableTopology S] →
        {G : Type u} →
          [inst_3 : Group G] →
            [inst_4 : MulAction G S] →
              [ContinuousConstSMul G S] →
                [surfaceProper : ProperlyDiscontinuousSMul G S] →
                  (a : ComplexGeometry.Atlas ℂ S) →
                    {s : S} →
                      {u : OpenPartialHomeomorph S ℂ} →
                        ComplexGeometry.RotationChart a s u → OpenPartialHomeomorph (MulAction.orbitRel.Quotient G S) ℂ

ComplexGeometry.surfaceOrbitChart_holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {s : S} {u : OpenPartialHomeomorph S ℂ}
  (c : ComplexGeometry.RotationChart a s u),
  ComplexGeometry.HolOn (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance
      (↑(ComplexGeometry.surfaceOrbitChart a c)) (ComplexGeometry.surfaceOrbitChart a c).source ∧
    ComplexGeometry.HolOn inferInstance (ComplexGeometry.surfaceQuotientAtlas a hG).charts
      (↑(ComplexGeometry.surfaceOrbitChart a c).symm) (ComplexGeometry.surfaceOrbitChart a c).target

ComplexGeometry.surfaceOrbitChart_source : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S) {s : S}
  {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u),
  (ComplexGeometry.surfaceOrbitChart a c).source = Quotient.mk (MulAction.orbitRel G S) '' c.coordinate.source

ComplexGeometry.surfaceQuotientAtlas : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          [ContinuousConstSMul G S] →
            (a : ComplexGeometry.Atlas ℂ S) →
              (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
                [T2Space S] →
                  [SecondCountableTopology S] →
                    [ProperlyDiscontinuousSMul G S] → ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S)

ComplexGeometry.surfaceQuotientAtlas_unique : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p)
  (c : ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S)),
  (∀ (s : S) (u : OpenPartialHomeomorph S ℂ) (r : ComplexGeometry.RotationChart a s u),
      ComplexGeometry.HolOn c.charts inferInstance (↑(ComplexGeometry.surfaceOrbitChart a r))
          (ComplexGeometry.surfaceOrbitChart a r).source ∧
        ComplexGeometry.HolOn inferInstance c.charts (↑(ComplexGeometry.surfaceOrbitChart a r).symm)
          (ComplexGeometry.surfaceOrbitChart a r).target) →
    ComplexGeometry.Hol c.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts id ∧
      ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts c.charts id

ComplexGeometry.surface_invariant_descent : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) (f : S → ℂ),
  ComplexGeometry.Hol a.charts inferInstance f →
    (∀ (g : G) (p : S), f (g • p) = f p) →
      ∃ F,
        ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance F ∧ ∀ (p : S), F ⟦p⟧ = f p

ComplexGeometry.surface_quotient_holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S] [inst_2 : SecondCountableTopology S] {G : Type u}
  [inst_3 : Group G] [inst_4 : MulAction G S] [inst_5 : ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p),
  ComplexGeometry.Hol a.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts (Quotient.mk (MulAction.orbitRel G S))

ComplexGeometry.symplecticBasisGraph : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ W

ComplexGeometry.symplecticBasisGraphFrame : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                (S : ComplexGeometry.SymplecticBasisData R r) →
                  (Ω : Matrix (Fin r) (Fin r) ℂ) → (Fin r → ℂ) ≃ₗ[ℂ] ↥(ComplexGeometry.symplecticBasisGraph S Ω)

ComplexGeometry.symplecticBasisGraphFrame_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W}
  {r : ℕ} (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
  ↑((ComplexGeometry.symplecticBasisGraphFrame S Ω) v) = S.complexBasis (v, -Ω.mulVec v)

ComplexGeometry.symplecticBasisGraph_lagrangian_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W}
  {r : ℕ} (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  (Module.finrank ℂ ↥(ComplexGeometry.symplecticBasisGraph S Ω) = r ∧
      ∀ x ∈ ComplexGeometry.symplecticBasisGraph S Ω,
        ∀ y ∈ ComplexGeometry.symplecticBasisGraph S Ω, (S.form x) y = 0) ↔
    Ω.transpose = Ω

ComplexGeometry.symplecticBasisGraph_transverse_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W}
  {r : ℕ} (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.symplecticBasisGraph S Ω)
      (ComplexGeometry.conjugate R (ComplexGeometry.symplecticBasisGraph S Ω)) ↔
    IsUnit (Ω.map Complex.im).det

ComplexGeometry.symplecticBasisHermitian : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                (S : ComplexGeometry.SymplecticBasisData R r) →
                  (Ω : Matrix (Fin r) (Fin r) ℂ) →
                    ↥(ComplexGeometry.symplecticBasisGraph S Ω) → ↥(ComplexGeometry.symplecticBasisGraph S Ω) → ℂ

ComplexGeometry.symplecticBasisHermitian_inertia : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W}
  {r : ℕ} (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (p q : ℕ),
      ComplexGeometry.HasInertia (fun v => v ⬝ᵥ (-2 • Ω.map Complex.im).mulVec v) p q →
        ComplexGeometry.HasHermitianInertia (ComplexGeometry.symplecticBasisHermitian S Ω) p q

ComplexGeometry.symplecticBasisHermitian_matrix : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W}
  {r : ℕ} (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (v w : Fin r → ℂ),
      ComplexGeometry.symplecticBasisHermitian S Ω ((ComplexGeometry.symplecticBasisGraphFrame S Ω) v)
          ((ComplexGeometry.symplecticBasisGraphFrame S Ω) w) =
        ∑ i, ∑ j, v i * (-2 * ↑(Ω i j).im) * (starRingEnd ℂ) (w j)

ComplexGeometry.symplecticGraphColumn : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Fin r → (Fin r → ℂ) × (Fin r → ℂ)

ComplexGeometry.symplecticGraph_hermitian : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (i j : Fin r),
      Complex.I *
          ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
            (fun k => (starRingEnd ℂ) ((ComplexGeometry.symplecticGraphColumn Ω j).1 k), fun k =>
              (starRingEnd ℂ) ((ComplexGeometry.symplecticGraphColumn Ω j).2 k)) =
        -2 * ↑(Ω i j).im

ComplexGeometry.symplecticGraph_isotropic_iff : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ),
  (∀ (i j : Fin r),
      ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
          (ComplexGeometry.symplecticGraphColumn Ω j) =
        0) ↔
    Ω.transpose = Ω

ComplexGeometry.symplecticGraph_pairing : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r),
  ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
      (ComplexGeometry.symplecticGraphColumn Ω j) =
    Ω j i - Ω i j

ComplexGeometry.torusAffine_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [inst_12 : FiniteDimensional ℂ E'] {V' : Type w}
  [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V'] [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW}
  [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W'] [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF}
  [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F'] [inst_21 : FiniteDimensional ℂ F']
  {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'} {R : ComplexGeometry.RealForm V W}
  {R' : ComplexGeometry.RealForm V' W'} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ]
  (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ'] (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (A : V →L[ℝ] V'), ComplexGeometry.Covariant P P' h A → ∀ (hΛ : ⋯), ⋯

ComplexGeometry.torusAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      [FiniteDimensional ℂ E] →
                                        [FiniteDimensional ℝ V] →
                                          [FiniteDimensional ℂ W] →
                                            [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V ⧸ Λ)

ComplexGeometry.torusPairAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      [FiniteDimensional ℂ E] →
                                        [FiniteDimensional ℝ V] →
                                          [FiniteDimensional ℂ W] →
                                            [FiniteDimensional ℂ F] →
                                              ComplexGeometry.Atlas (E × F × F) (B × (V ⧸ Λ) × V ⧸ Λ)

ComplexGeometry.torus_base_change : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
  [inst_12 : DiscreteTopology ↥Λ],
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas (ComplexGeometry.pullbackFamily P a' f hf) Λ).charts
    (ComplexGeometry.torusAtlas P Λ).charts fun p => (f p.1, p.2)

ComplexGeometry.torus_cover_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ],
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
    (p.1, Λ.mkQ p.2)

ComplexGeometry.torus_fibres : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B] {E : Type uE}
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (b : B),
  CompactSpace (V ⧸ Λ) ∧
    ConnectedSpace (V ⧸ Λ) ∧
      LieAddGroup (modelWithCornersSelf ℂ F) 1 (V ⧸ Λ) ∧
        ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts (ComplexGeometry.torusAtlas P Λ).charts
          fun x => (b, x)

ComplexGeometry.torus_local_lift : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B] {E : Type uE}
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] (Λ : Submodule ℤ V)
  [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (t : B → V ⧸ Λ),
  Continuous t → ∀ (b : B), ∃ U, b ∈ U ∧ ∃ s, ContinuousOn s ↑U ∧ ∀ z ∈ U, Λ.mkQ (s z) = t z

ComplexGeometry.torus_operations : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ],
  (ComplexGeometry.Hol a.charts (ComplexGeometry.torusAtlas P Λ).charts fun b => (b, 0)) ∧
    (ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
        (p.1, -p.2)) ∧
      ComplexGeometry.Hol (ComplexGeometry.torusPairAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
        (p.1, p.2.1 + p.2.2)

ComplexGeometry.torus_projection : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B] {E : Type uE}
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ],
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.torusAtlas P Λ).charts a.charts Prod.fst ∧ IsProperMap Prod.fst

ComplexGeometry.torus_restriction : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B] {E : Type uE}
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (U : TopologicalSpace.Opens B),
  ∃ e,
    ComplexGeometry.Bihol
        (ComplexGeometry.torusAtlas
            (ComplexGeometry.pullbackFamily P (ComplexGeometry.restrictedAtlas a U) Subtype.val ⋯) Λ).charts
        (ComplexGeometry.restrictedAtlas (ComplexGeometry.torusAtlas P Λ)
            { carrier := {p | p.1 ∈ U}, is_open' := ⋯ }).charts
        e ∧
      ∀ (p : ↥U × V ⧸ Λ), ↑(e p) = (↑p.1, p.2)

ComplexGeometry.total_projection_descent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B]
  {Λ : Submodule ℤ V} [inst_11 : T2Space B] [inst_12 : SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ]
  [inst_14 : IsZLattice ℝ Λ] (D : ComplexGeometry.AffineTorusData P Λ) {X : Type v} [inst_15 : TopologicalSpace X]
  (q : B × V ⧸ Λ → X) (hq : IsQuotientCoveringMap q G) {Y : Type w} [inst_16 : TopologicalSpace Y] {H : Type uE}
  [inst_17 : NormedAddCommGroup H] [inst_18 : NormedSpace ℂ H] (c : ComplexGeometry.Atlas H Y) (f : B → Y),
  ComplexGeometry.Hol a.charts c.charts f →
    (∀ (g : G) (b : B), f (g • b) = f b) →
      ∃ p,
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts c.charts p ∧
          ∀ (b : B) (x : V ⧸ Λ), p (q (b, x)) = f b

ComplexGeometry.transporter_preimage : ∀ {G : Type u} [inst : Group G] {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
  [inst_3 : MulAction G X] [inst_4 : MulAction G Y] (p : X → Y),
  Function.Surjective p →
    (∀ (g : G) (x : X), p (g • x) = g • p x) →
      ∀ (K L : Set Y),
        {g | ((fun y => g • y) '' K ∩ L).Nonempty} = {g | ((fun x => g • x) '' p ⁻¹' K ∩ p ⁻¹' L).Nonempty}

ComplexGeometry.triangleCompactAtlas : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n →
          ComplexGeometry.Atlas ℂ (ComplexGeometry.CompactifiedTriangleQuotient G)

ComplexGeometry.triangleCoordinate : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ

ComplexGeometry.triangleCoordinate_holomorphic : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.complexCharts
    (ComplexGeometry.triangleCoordinate T)

ComplexGeometry.triangleCoordinate_orbits : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  ComplexGeometry.triangleCoordinate T z = ComplexGeometry.triangleCoordinate T w ↔
    ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G w

ComplexGeometry.triangleCoordinate_orders : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
        { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₁ =
      ↑m ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₂ =
        ↑n ∧
      ∀ (z : UpperHalfPlane),
        ComplexGeometry.triangleCoordinate T z ≠ 0 →
          ComplexGeometry.triangleCoordinate T z ≠ 1 →
            ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
                { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) z =
              1

ComplexGeometry.triangleCoordinate_primitive_pole : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n),
  ∃ ε Y,
    0 < ε ∧
      T.height ≤ Y ∧
        ∃ u,
          AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
            u 0 ≠ 0 ∧
              ∀ (z : UpperHalfPlane),
                Y < (↑(T.cusp z)).im →
                  ‖ComplexGeometry.triangleCuspExponential T z‖ < ε ∧
                    (ComplexGeometry.triangleCoordinate T z)⁻¹ =
                      ComplexGeometry.triangleCuspExponential T z * u (ComplexGeometry.triangleCuspExponential T z)

ComplexGeometry.triangleCornerCoordinate : UpperHalfPlane → ℂ → UpperHalfPlane → ℂ

ComplexGeometry.triangleCuspExponential : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ

ComplexGeometry.triangleOrbit : (G : Type uG) →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → UpperHalfPlane → MulAction.orbitRel.Quotient G UpperHalfPlane

ComplexGeometry.triangleSphereCoordinate : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n → ComplexGeometry.CompactifiedTriangleQuotient G ≃ₜ RiemannSphere

ComplexGeometry.triangleSphereCoordinate_biholomorphic : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Bihol (ComplexGeometry.triangleCompactAtlas T).charts inferInstance
      (ComplexGeometry.triangleSphereCoordinate T) ∧
    (ComplexGeometry.triangleSphereCoordinate T) ↑(ComplexGeometry.triangleOrbit G T.p₁) = ↑0 ∧
      (ComplexGeometry.triangleSphereCoordinate T) ↑(ComplexGeometry.triangleOrbit G T.p₂) = ↑1 ∧
        (ComplexGeometry.triangleSphereCoordinate T) OnePoint.infty = OnePoint.infty

ComplexGeometry.triangleSphereCoordinate_unique : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n) (e : ComplexGeometry.CompactifiedTriangleQuotient G ≃ₜ RiemannSphere),
  ComplexGeometry.Bihol (ComplexGeometry.triangleCompactAtlas T).charts inferInstance e →
    e ↑(ComplexGeometry.triangleOrbit G T.p₁) = ↑0 →
      e ↑(ComplexGeometry.triangleOrbit G T.p₂) = ↑1 →
        e OnePoint.infty = OnePoint.infty → e = ComplexGeometry.triangleSphereCoordinate T

ComplexGeometry.triangle_chamber_avoids_reflections : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n), ∀ z ∈ T.chamber, ∀ (i : Fin 3), (T.reflection i) z ≠ z

ComplexGeometry.triangle_primitive_sectors : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ}
  (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₁ m 0 1 ∧
    ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₂ n 1 2

ComplexGeometry.upperAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane

ComplexGeometry.vectorAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V)

ComplexGeometry.vectorAtlas_chart : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Q : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ComplexGeometry.HolOn (ComplexGeometry.vectorAtlas P).charts inferInstance
          (↑(ComplexGeometry.periodChart P Q e he)) (ComplexGeometry.periodChart P Q e he).source ∧
        ComplexGeometry.HolOn inferInstance (ComplexGeometry.vectorAtlas P).charts
          (↑(ComplexGeometry.periodChart P Q e he).symm) (ComplexGeometry.periodChart P Q e he).target

ComplexGeometry.vectorAtlas_real_compatible : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.realProductCharts a) id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.vectorAtlas P).charts id

ComplexGeometry.vectorAtlas_unique : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (c : ComplexGeometry.Atlas (E × F) (B × V)),
  ComplexGeometry.Smooth c.charts (ComplexGeometry.realProductCharts a) id ∧
      ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) c.charts id →
    (∀ (b : B), ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts c.charts fun x => (b, x)) →
      (∀ (x : V), ComplexGeometry.Hol a.charts c.charts fun b => (b, x)) →
        ComplexGeometry.Hol c.charts (ComplexGeometry.vectorAtlas P).charts id ∧
          ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts c.charts id

ComplexGeometry.vector_base_change : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) {B' : Type u} [inst_9 : TopologicalSpace B'] {E' : Type v}
  [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
  (a' : ComplexGeometry.Atlas E' B') (f : B' → B) (hf : ComplexGeometry.Hol a'.charts a.charts f),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas (ComplexGeometry.pullbackFamily P a' f hf)).charts
    (ComplexGeometry.vectorAtlas P).charts fun p => (f p.1, p.2)

ComplexGeometry.vector_projection : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst

ComplexGeometry.vector_sections_fibres : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (x : V), ComplexGeometry.Hol a.charts (ComplexGeometry.vectorAtlas P).charts fun b => (b, x)) ∧
    ∀ (b : B),
      ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.vectorAtlas P).charts fun x => (b, x)

ComplexManifold.affineLatticeHomeomorph : {V : Type u} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : AddSubgroup V) → (A : V ≃L[ℝ] V) → (m : ℕ) → 0 < m → A ^ m = 1 → (∀ x ∈ Λ, A x ∈ Λ) → V → V ⧸ Λ ≃ₜ V ⧸ Λ

ComplexManifold.affineLatticeHomeomorph_apply : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (m : ℕ)
  (hm : 0 < m) (hAm : A ^ m = 1) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v x : V),
  (ComplexManifold.affineLatticeHomeomorph Λ A m hm hAm hΛ v) ↑x = ↑(A x + (1 / ↑m) • v)

ComplexManifold.affineLatticeHomeomorph_symm_apply : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (m : ℕ)
  (hm : 0 < m) (hAm : A ^ m = 1) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v x : V),
  (ComplexManifold.affineLatticeHomeomorph Λ A m hm hAm hΛ v).symm ↑x = ↑(A.symm (x - (1 / ↑m) • v))

ComplexManifold.affineLattice_iterate : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (m : ℕ)
  (hm : 0 < m) (hAm : A ^ m = 1) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v : V),
  A v = v →
    ∀ (k : ℕ) (x : V),
      (⇑(ComplexManifold.affineLatticeHomeomorph Λ A m hm hAm hΛ v))^[k] ↑x = ↑((A ^ k) x + (↑k / ↑m) • v)

ComplexManifold.affineLattice_period : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (m : ℕ)
  (hm : 0 < m) (hAm : A ^ m = 1) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v : V),
  A v = v → v ∈ Λ → ∀ (x : V ⧸ Λ), (⇑(ComplexManifold.affineLatticeHomeomorph Λ A m hm hAm hΛ v))^[m] x = x

ComplexManifold.affine_coprime_free : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
  (χ : V →L[ℝ] ℝ) (m : ℕ),
  0 < m →
    ∀ (v : V) (c : ℤ),
      (∀ (x : V), χ (A x) = χ x) →
        (∀ x ∈ Λ, ∃ z, χ x = ↑z) →
          χ v = ↑c → c.gcd ↑m = 1 → ∀ (k : ℕ) (x : V), 0 < k → k < m → (A ^ k) x + (↑k / ↑m) • v - x ∉ Λ

ComplexManifold.base_coordinate_power : ∀ {M : Type v} [inst : TopologicalSpace M] [T2Space M] {n : ℕ} {Q : Type w} [TopologicalSpace Q] (q : M → Q) (F : Q → ℂ)
  (π : M → ℂ) (m : ℕ),
  (∀ (x : M), F (q x) = π x ^ m) →
    ∀ (φ : OpenPartialHomeomorph M (Fin n → ℂ)) (j : Fin n),
      (∀ x ∈ φ.source, π x = ↑φ x j) → ∀ z ∈ φ.target, F (q (↑φ.symm z)) = z j ^ m

ComplexManifold.contDiffOn_infty_of_one : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {F : Type v} [inst_2 : NormedAddCommGroup F]
  [inst_3 : NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {s : Set E},
  IsOpen s → ∀ {f : E → F}, ContDiffOn ℂ 1 f s → ContDiffOn ℂ (↑⊤) f s

ComplexManifold.cyclicAction : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type v} →
        [inst_2 : TopologicalSpace M] →
          [inst_3 : ChartedSpace E M] →
            (m : ℕ) →
              [NeZero m] →
                (a : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M M 1) →
                  (∀ (x : M), (⇑a)^[m] x = x) → MulAction (Multiplicative (ZMod m)) M

ComplexManifold.cyclicAction_free : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ) [inst_5 : NeZero m]
  (a : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M M 1) (hm : ∀ (x : M), (⇑a)^[m] x = x),
  (∀ (k : ℕ) (x : M), 0 < k → k < m → (⇑a)^[k] x ≠ x) → ∀ (g : Multiplicative (ZMod m)) (x : M), g • x = x → g = 1

ComplexManifold.cyclicAction_holomorphic : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ) [inst_5 : NeZero m]
  (a : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M M 1) (hm : ∀ (x : M), (⇑a)^[m] x = x)
  (g : Multiplicative (ZMod m)), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x

ComplexManifold.cyclicAction_smul : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ) [inst_5 : NeZero m]
  (a : Diffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) M M 1) (hm : ∀ (x : M), (⇑a)^[m] x = x) (k : ℕ)
  (x : M), Multiplicative.ofAdd ↑k • x = (⇑a)^[k] x

ComplexManifold.cyclic_base_descent : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : T2Space M] [inst_4 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ)
  [inst_6 : NeZero m] [inst_7 : MulAction (Multiplicative (ZMod m)) M]
  [inst_8 : ContinuousConstSMul (Multiplicative (ZMod m)) M]
  (hfree : ∀ (g : Multiplicative (ZMod m)) (x : M), g • x = x → g = 1),
  (∀ (g : Multiplicative (ZMod m)), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (π : M → ℂ),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ) 1 π →
        ∀ (ζ : ℂ),
          IsPrimitiveRoot ζ m →
            (∀ (x : M), π (Multiplicative.ofAdd 1 • x) = ζ * π x) →
              have hq := ⋯;
              ∃! F, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ) 1 F ∧ ∀ (x : M), F ⟦x⟧ = π x ^ m

ComplexManifold.cyclic_holomorphic_quotient : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ) [inst_5 : NeZero m]
  [inst_6 : T2Space M] [SecondCountableTopology M] [inst_8 : MulAction (Multiplicative (ZMod m)) M]
  [inst_9 : ContinuousConstSMul (Multiplicative (ZMod m)) M]
  (hfree : ∀ (g : Multiplicative (ZMod m)) (x : M), g • x = x → g = 1),
  (∀ (g : Multiplicative (ZMod m)), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    have hq := ⋯;
    IsManifold (modelWithCornersSelf ℂ E) 1 (MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) M) ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1
          (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m)) M)) ∧
        ∀ (y : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) M), Nat.card { x // ⟦x⟧ = y } = m

ComplexManifold.finite_holomorphic_quotient : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : T2Space M] [SecondCountableTopology M] [inst_5 : ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] {G : Type w} [inst_7 : Group G] [inst_8 : Finite G]
  [inst_9 : MulAction G M] [inst_10 : ContinuousConstSMul G M] (hfree : ∀ (g : G) (x : M), g • x = x → g = 1),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    have hq := ⋯;
    IsManifold (modelWithCornersSelf ℂ E) 1 (MulAction.orbitRel.Quotient G M) ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1
          (Quotient.mk (MulAction.orbitRel G M)) ∧
        T2Space (MulAction.orbitRel.Quotient G M) ∧
          SecondCountableTopology (MulAction.orbitRel.Quotient G M) ∧
            ∀ (y : MulAction.orbitRel.Quotient G M), Nat.card { x // ⟦x⟧ = y } = Nat.card G

ComplexManifold.holomorphic_descent : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {F : Type v} [inst_2 : NormedAddCommGroup F]
  [inst_3 : NormedSpace ℂ F] {M : Type w} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type a} [inst_7 : TopologicalSpace Q] {G : Type b} [inst_8 : Group G]
  [inst_9 : MulAction G M] {Z : Type c} [inst_10 : TopologicalSpace Z] [inst_11 : ChartedSpace F Z] {q : M → Q}
  (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : M → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f →
        (∀ (g : G) (x : M), f (g • x) = f x) →
          ∃! Φ, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ∧ ∀ (x : M), Φ (q x) = f x

ComplexManifold.lattice_extension_identities : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type v} [Fintype ι]
  (Λ : Submodule ℤ V) (bℤ : Module.Basis ι ℤ ↥Λ) (bℝ : Module.Basis ι ℝ V),
  (∀ (i : ι), ↑(bℤ i) = bℝ i) →
    ∀ (A : ↥Λ ≃ₗ[ℤ] ↥Λ) (χ : ↥Λ →ₗ[ℤ] ℤ) (AR : V ≃L[ℝ] V) (χR : V →L[ℝ] ℝ),
      (∀ (x : ↥Λ), AR ↑x = ↑(A x)) →
        (∀ (x : ↥Λ), χR ↑x = ↑(χ x)) →
          ∀ (m : ℕ),
            A ^ m = 1 →
              ∀ (v : ↥Λ), A v = v → (∀ (x : ↥Λ), χ (A x) = χ x) → AR ^ m = 1 ∧ AR ↑v = ↑v ∧ ∀ (x : V), χR (AR x) = χR x

ComplexManifold.lattice_extensions : ∀ {V : Type u} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type v} [Fintype ι]
  (Λ : Submodule ℤ V) (bℤ : Module.Basis ι ℤ ↥Λ) (bℝ : Module.Basis ι ℝ V),
  (∀ (i : ι), ↑(bℤ i) = bℝ i) →
    ∀ (A : ↥Λ ≃ₗ[ℤ] ↥Λ) (χ : ↥Λ →ₗ[ℤ] ℤ), (∃! AR, ∀ (x : ↥Λ), AR ↑x = ↑(A x)) ∧ ∃! χR, ∀ (x : ↥Λ), χR ↑x = ↑(χ x)

ComplexManifold.maxAtlas : {H : Type u} →
  [inst : TopologicalSpace H] →
    {M : Type v} →
      [inst_1 : TopologicalSpace M] → StructureGroupoid H → ChartedSpace H M → Set (OpenPartialHomeomorph M H)

ComplexManifold.quotient_atlas_unique : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type w} [inst_5 : TopologicalSpace Q]
  {q : M → Q} (c₁ c₂ : ChartedSpace E Q),
  Function.Surjective q →
    IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q →
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q →
        IsManifold (modelWithCornersSelf ℂ E) 1 Q →
          IsManifold (modelWithCornersSelf ℂ E) 1 Q →
            ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) c₁ =
              ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) c₂

ComplexManifold.quotient_isManifold : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {M : Type v} [inst_2 : TopologicalSpace M]
  [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type w} [inst_5 : TopologicalSpace Q]
  {G : Type a} [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    IsManifold (modelWithCornersSelf ℂ E) 1 Q ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q
```

## At 565927db (after merging center/native eb058ecd)

The 909 names were re-printed at 565927db (same `ppExpr` method, all 909 resolve). Nine types changed,
all by the landed C3 amendment (recert table §4: binder drops in N11, N19, N22, N27 and the strengthened
N28 conclusion); the other 900 are byte-identical to the list above. The nine head types:

```text
Center.Native.Complex.finite_quotient_characters : ∀ (c : ℂ),
  ∃ R₁ R₂,
    (∀ (x : Fin 4 → ℂ),
        (Center.Native.Complex.nativePeriodMap (Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint)
              (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint)
              (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeFirstPoint))
            ((Matrix.map Center.Native.A₁ Int.cast).mulVec x) =
          R₁
            ((Center.Native.Complex.nativePeriodMap
                (Center.Native.Complex.scalarLift Center.Native.Complex.nativeFirstPoint)
                (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeFirstPoint)
                (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeFirstPoint))
              x)) ∧
      (∀ (x : Fin 4 → ℂ),
          (Center.Native.Complex.nativePeriodMap
                (Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint)
                (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint)
                (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeSecondPoint))
              ((Matrix.map Center.Native.A₂ Int.cast).mulVec x) =
            R₂
              ((Center.Native.Complex.nativePeriodMap
                  (Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint)
                  (Center.Native.Complex.firstAffineFunction Center.Native.Complex.nativeSecondPoint)
                  (Center.Native.Complex.shiftedSecond c Center.Native.Complex.nativeSecondPoint))
                x)) ∧
        ∃ e₁ e₂,
          (∀ (v : Fin 2 → ℂ), e₁ (R₁ v) = ![Complex.exp (4 * ↑Real.pi * Complex.I / 3) * e₁ v 0, e₁ v 1]) ∧
            ∀ (v : Fin 2 → ℂ), e₂ (R₂ v) = ![Complex.I * e₂ v 0, e₂ v 1]

Center.Native.Complex.firstAffineFunction_root_sign_independent : ∀ (F f : UpperHalfPlane → ℂ),
  Center.Native.Complex.FirstAffineCondition f → f = Center.Native.Complex.firstAffineFunction

Center.Native.Complex.nativeOpenFibre_complex : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane),
  ∃ a,
    CompactSpace (Center.Native.Complex.NativeOpenFibre z) ∧
      ComplexGeometry.Hol a.charts (Center.Native.Complex.constructedOpenAtlas c hc).charts Subtype.val ∧
        IsCancelSMul (↥(MulAction.stabilizer Center.Native.Γ z))
            (Center.Native.E 4 ⧸ Center.Native.Complex.nativeFullLattice) ∧
          ∃ b,
            ComplexGeometry.Bihol b.charts a.charts (Center.Native.Complex.nativeOpenFibreHomeomorph z) ∧
              ComplexGeometry.Hol
                (ComplexGeometry.fibreTorusAtlas (Center.Native.Complex.constructedPeriodInput c hc).periods
                    Center.Native.Complex.nativeFullLattice z).charts
                b.charts
                (Quotient.mk
                  (MulAction.orbitRel (↥(MulAction.stabilizer Center.Native.Γ z))
                    (Center.Native.E 4 ⧸ Center.Native.Complex.nativeFullLattice)))

ComplexGeometry.differentialRatio : {X : Type uX} →
  [inst : TopologicalSpace X] →
    [T2Space X] →
      [SecondCountableTopology X] →
        [ConnectedSpace X] →
          (a : ComplexGeometry.Atlas ℂ X) →
            (f g : X → ℂ) → ComplexGeometry.CurveMeromorphic a f → ComplexGeometry.CurveMeromorphic a g → X → ℂ

ComplexGeometry.differentialRatio_exists_unique : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f g : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    ComplexGeometry.CurveMeromorphic a g → ∃! K, ComplexGeometry.DifferentialRatio a f g K

ComplexGeometry.differentialRatio_spec : ∀ {X : Type uX} [inst : TopologicalSpace X] [inst_1 : T2Space X] [inst_2 : SecondCountableTopology X]
  [inst_3 : ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (f g : X → ℂ) (hf : ComplexGeometry.CurveMeromorphic a f)
  (hg : ComplexGeometry.CurveMeromorphic a g),
  ComplexGeometry.DifferentialRatio a f g (ComplexGeometry.differentialRatio a f g hf hg)

ComplexGeometry.sphereMap_meromorphic_coordinate : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (H : X → RiemannSphere),
  ComplexGeometry.Hol a.charts ComplexGeometry.sphereAtlas.charts H →
    ComplexGeometry.CurveMeromorphic a (ComplexGeometry.sphereFiniteCoordinate ∘ H)

ComplexGeometry.sphere_torsor_translate : ∀ {ι : Type uI} (k : ℤ) (L : ComplexGeometry.LineTransition ComplexGeometry.sphereAtlas ι)
  (e : ComplexGeometry.LineIso L (ComplexGeometry.sphereLine k)) (T : ComplexGeometry.AffineLineTorsor L)
  (s : ComplexGeometry.TorsorSection T) (p : Polynomial ℂ),
  ComplexGeometry.PolynomialDegreeLE p k →
    ∃! t,
      ∀ (i : ι) (z : ℂ),
        ↑z ∈ L.domain i → e.coefficient false i ↑z * (t.coefficient i ↑z - s.coefficient i ↑z) = Polynomial.eval z p

ComplexGeometry.squareRoot_character_from_order : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (F G c : X → ℂ),
  ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts F →
    ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts c →
      (∀ (x : X), c x ≠ 0) →
        (∀ (x : X), F x ^ 2 = G x) →
          ∀ (e : X ≃ₜ X),
            ComplexGeometry.Bihol a.charts a.charts e →
              (∀ (x : X), G (e x) = c x ^ 2 * G x) →
                ∀ (p : X),
                  e p = p →
                    ∀ (k : ℕ),
                      ComplexGeometry.curveMeromorphicOrder a F p = ↑k →
                        ∀ (chart : ComplexGeometry.CenteredCurveChart a p) (ζ : ℂ),
                          deriv (fun z => ↑chart.chart (e (↑chart.chart.symm z))) 0 = ζ →
                            c p = ζ ^ k → ∀ (x : X), F (e x) = c x * F x
```
