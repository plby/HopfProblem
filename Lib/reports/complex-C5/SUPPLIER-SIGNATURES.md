# Actual supplier signatures at 729e943e

Output of `#check @name` (with `import Lib`, `import Center`) for every earlier interface name that the C5 ledger records list under "dependencies — exact earlier interface names", "named frozen ..." and "named source-order prerequisite outputs", excluding C5 outputs and the source-node labels N01–N38 that these fields also contain. 117 declarations; all resolve. All 912 declaration names declared in the ledger's frozen supplier blocks (§3) and all 839 HEAD dependency names also resolve at this head (scratch probes `BlockCheck.lean`, `HeadCheck.lean`: exit 0, no error).

```text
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
Center.Native.Complex.NativeFanIndex : Type
Center.Native.Complex.NativeFilledNeighborhood : ℝ → Type
Center.Native.Complex.NativeMarkedCuspReceipt : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type
@Center.Native.Complex.NativeMarkedCuspReceipt.annulus : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.NativeMarkedCuspReceipt c hc → Center.Native.Complex.NativeAnnularParameters c
Center.Native.Complex.PeriodInput.periods : Center.Native.Complex.PeriodInput →
  ComplexGeometry.HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas Center.Native.Complex.realForm
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.Complex.coarseBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.BaseOrbifold
Center.Native.Complex.constructedPeriodInput : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → Center.Native.Complex.PeriodInput
Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ
Center.Native.Complex.firstAffineFunction : UpperHalfPlane → ℂ
Center.Native.Complex.graphMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
Center.Native.Complex.nativeAffineGauge : ℂ → ℂ → Fin 2 → ℂ
Center.Native.Complex.nativeAffinePolynomial : ℂ → Fin 4 → ℂ
Center.Native.Complex.nativeCoarseCoordinate : UpperHalfPlane → ℂ
Center.Native.Complex.nativeDeckAffine : ComplexGeometry.ConstantAffineAction Center.Native.Complex.baseAtlas
  (Center.Native.E 4) ↥Center.Native.paperData.DeckGroup
Center.Native.Complex.nativeDeckBaseAction : MulAction (↥Center.Native.paperData.DeckGroup) UpperHalfPlane
Center.Native.Complex.nativeExactExtension : ComplexGeometry.ExactLatticeExtension
  Center.Native.Complex.nativeDeckAffine Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFaceCone : ℤ → ℤ → Bool → Finset (Fin 3) → Set (Fin 3 → ℝ)
Center.Native.Complex.nativeFanHeightOne : ComplexGeometry.HeightOneFan Center.Native.Complex.nativeSmoothFan
Center.Native.Complex.nativeFilledNeighborhoodTopology : (ρ : ℝ) →
  TopologicalSpace (Center.Native.Complex.NativeFilledNeighborhood ρ)
Center.Native.Complex.nativeFullLattice : Submodule ℤ (Center.Native.E 4)
Center.Native.Complex.nativeFullLattice_discrete : DiscreteTopology ↥Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFullLattice_full : IsZLattice ℝ Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeLastPlane : Submodule ℤ (Fin 4 → ℤ)
Center.Native.Complex.nativeLogPeriodMap : ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ
Center.Native.Complex.nativeNilpotent : Matrix (Fin 4) (Fin 4) ℤ
Center.Native.Complex.nativePeriodMap : ℂ → ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ
Center.Native.Complex.nativeSmoothFan : ComplexGeometry.SmoothFan 3 Center.Native.Complex.NativeFanIndex
Center.Native.Complex.nativeTriangle : ComplexGeometry.ReflectedTriangle Center.Native.Γ 3 4
Center.Native.Complex.periodMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 4) ℂ
Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)
Center.Native.Complex.scalarLift : UpperHalfPlane → ℂ
Center.Native.Complex.shiftedSecond : ℂ → UpperHalfPlane → ℂ
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Atlas.mk : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace X] →
          (charts : ChartedSpace E X) → IsManifold (modelWithCornersSelf ℂ E) 1 X → ComplexGeometry.Atlas E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.CuspLogQuotient : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Type
ComplexGeometry.CuspPeriodData : ℕ → Type
@ComplexGeometry.CuspPeriodData.correction : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℂ → Matrix (Fin r) (Fin r) ℂ
@ComplexGeometry.CuspPeriodData.mk : {r : ℕ} →
  (radius : ℝ) →
    0 < radius →
      radius < 1 →
        (monodromy : Matrix (Fin r) (Fin r) ℤ) →
          IsUnit monodromy.det →
            (correction : ℂ → Matrix (Fin r) (Fin r) ℂ) →
              (∀ (i j : Fin r), AnalyticOnNhd ℂ (fun (q : ℂ) => correction q i j) (Metric.ball 0 radius)) →
                (∀ (s : ℂ),
                    -Real.log radius / (2 * Real.pi) < s.im →
                      IsUnit
                        ((-s • monodromy.map Int.cast + correction (Complex.exp (2 * ↑Real.pi * Complex.I * s))).map
                            Complex.im).det) →
                  ComplexGeometry.CuspPeriodData r
@ComplexGeometry.CuspPeriodData.monodromy : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Matrix (Fin r) (Fin r) ℤ
@ComplexGeometry.CuspPeriodData.radius : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℝ
@ComplexGeometry.CuspToricQuotient : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Type
ComplexGeometry.GraphComplex : ℕ → Type
ComplexGeometry.GraphReal : ℕ → Type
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
ComplexGeometry.HolomorphicUnitCocycle : ℕ → ℝ → Type
@ComplexGeometry.HolomorphicUnitCocycle.mk : {r : ℕ} →
  {ρ : ℝ} →
    (value : (Fin r → ℤ) → ℂ → Fin r → ℂ) →
      (∀ (ell : Fin r → ℤ) (j : Fin r), AnalyticOnNhd ℂ (fun (q : ℂ) => value ell q j) (Metric.ball 0 ρ)) →
        (∀ (ell : Fin r → ℤ) (q : ℂ), ‖q‖ < ρ → ∀ (j : Fin r), value ell q j ≠ 0) →
          (∀ (q : ℂ), ‖q‖ < ρ → ∀ (j : Fin r), value 0 q j = 1) →
            (∀ (ell μ : Fin r → ℤ) (q : ℂ),
                ‖q‖ < ρ → ∀ (j : Fin r), value (ell + μ) q j = value ell q j * value μ q j) →
              ComplexGeometry.HolomorphicUnitCocycle r ρ
ComplexGeometry.RealForm : (V : Type u_1) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type u_2) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max u_1 u_2)
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
@ComplexGeometry.ResidualLatticeFibre : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type u_3} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type u_4} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type u_5} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) → ComplexGeometry.ExactLatticeExtension D Λ → B → Type u_3
@ComplexGeometry.Smooth : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.SmoothCone.characterMonoid : {n : ℕ} → ComplexGeometry.SmoothCone n → AddSubmonoid (Fin n → ℤ)
@ComplexGeometry.SmoothCone.characterPoint : {n : ℕ} → ComplexGeometry.SmoothCone n → Type
@ComplexGeometry.SmoothCone.realCone : {n : ℕ} → ComplexGeometry.SmoothCone n → Set (Fin n → ℝ)
ComplexGeometry.SmoothFan : ℕ → Type u_1 → Type u_1
@ComplexGeometry.SmoothFan.cone : {n : ℕ} →
  {ι : Type u_1} → ComplexGeometry.SmoothFan n ι → ι → ComplexGeometry.SmoothCone n
@ComplexGeometry.ToricFanSpace : {n : ℕ} → {ι : Type u_1} → ComplexGeometry.SmoothFan n ι → Type u_1
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens ((Fin r → ℂ) × ℂ)
@ComplexGeometry.ToricTube : {r : ℕ} →
  {ι : Type u_1} → (fan : ComplexGeometry.SmoothFan (r + 1) ι) → ComplexGeometry.HeightOneFan fan → ℝ → Type u_1
@ComplexGeometry.blockExponential_eq_exp : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
  (v : ComplexGeometry.GraphComplex r),
  ComplexGeometry.blockExponential B s v = (NormedSpace.exp (s • ComplexGeometry.blockNilpotentOperator B)) v
@ComplexGeometry.blockNilpotentOperator : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] ComplexGeometry.GraphComplex r
@ComplexGeometry.blockNilpotentOperator_apply : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
  (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.blockNilpotentOperator B) v = ComplexGeometry.blockNilpotent B v
@ComplexGeometry.blockNilpotentOperator_square : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.blockNilpotentOperator B ∘SL ComplexGeometry.blockNilpotentOperator B = 0
@ComplexGeometry.blockPeriod : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) × (Fin r → ℂ) → Fin r → ℂ
@ComplexGeometry.blockPeriod_exp_kernel : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ),
  Submodule.map (↑(NormedSpace.exp (-s • ComplexGeometry.blockNilpotentOperator B)))
      (ComplexGeometry.originalGraphPlane (-s • B + C)) =
    ComplexGeometry.originalGraphPlane C
@ComplexGeometry.blockPeriod_exponential : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
  (v : (Fin r → ℂ) × (Fin r → ℂ)),
  ComplexGeometry.blockPeriod (-s • B + C) (ComplexGeometry.blockExponential B s v) = ComplexGeometry.blockPeriod C v
@ComplexGeometry.blockPeriod_kernel_graph : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  {v : ComplexGeometry.GraphComplex r | ComplexGeometry.blockPeriod Z v = 0} = ↑(ComplexGeometry.originalGraphPlane Z) ∧
    ComplexGeometry.originalGraphPlane Z =
      Submodule.comap (↑↑(ComplexGeometry.graphBlockExchange r)) (ComplexGeometry.normalizedPlane r Z)
@ComplexGeometry.blockPeriod_kernel_untwisted : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ),
  ComplexGeometry.blockExponential B (-s) ''
      {v : (Fin r → ℂ) × (Fin r → ℂ) | ComplexGeometry.blockPeriod (-s • B + C) v = 0} =
    {v : (Fin r → ℂ) × (Fin r → ℂ) | ComplexGeometry.blockPeriod C v = 0}
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
@ComplexGeometry.complexify : {V : Type u_2} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_3} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type u_1} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type u_3} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
@ComplexGeometry.conjugate : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → Submodule ℂ W → Submodule ℂ W
@ComplexGeometry.correctedToricAction : {r : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (B : Matrix (Fin r) (Fin r) ℤ) →
          ComplexGeometry.ShearInvariantFan fan B →
            (ρ : ℝ) →
              ComplexGeometry.HolomorphicUnitCocycle r ρ →
                (Fin r → ℤ) → ComplexGeometry.ToricTube fan hfan ρ ≃ₜ ComplexGeometry.ToricTube fan hfan ρ
@ComplexGeometry.cuspExpPoint : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ) → ↥(ComplexGeometry.ToricOpen r D.radius)
@ComplexGeometry.cuspExponentiation : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.CuspLogQuotient D ≃ₜ ComplexGeometry.CuspToricQuotient D
@ComplexGeometry.cuspGraphMatrix : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℂ → Matrix (Fin r) (Fin r) ℂ
@ComplexGeometry.cuspHeight : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℝ
@ComplexGeometry.cuspLogAtlas : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.Atlas (ℂ × (Fin r → ℂ)) (ComplexGeometry.CuspLogQuotient D)
@ComplexGeometry.cuspLogMk : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ) → ComplexGeometry.CuspLogQuotient D
@ComplexGeometry.cuspLogQuotientTopology : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → TopologicalSpace (ComplexGeometry.CuspLogQuotient D)
@ComplexGeometry.cuspToricAction : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    MulAction (Multiplicative (Fin r → ℤ)) ↥(ComplexGeometry.ToricOpen r D.radius)
@ComplexGeometry.cuspToricAtlas : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.Atlas ((Fin r → ℂ) × ℂ) (ComplexGeometry.CuspToricQuotient D)
@ComplexGeometry.cuspToricMk : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ↥(ComplexGeometry.ToricOpen r D.radius) → ComplexGeometry.CuspToricQuotient D
@ComplexGeometry.cuspToricQuotientTopology : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → TopologicalSpace (ComplexGeometry.CuspToricQuotient D)
@ComplexGeometry.graphQuotient : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] Fin r → ℂ
@ComplexGeometry.graphQuotient_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.graphQuotient Z) v = Z.mulVec v.1 + v.2
@ComplexGeometry.graphQuotient_real : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphReal r),
  (ComplexGeometry.graphQuotient Z) ((ComplexGeometry.normalizedRealForm r).embed v) =
      ComplexGeometry.realGraphPeriod Z v ∧
    ComplexGeometry.realGraphPeriod Z v = ComplexGeometry.normalizedCoordinate r Z (v.2, v.1)
ComplexGeometry.normalizedRealForm : (n : ℕ) →
  ComplexGeometry.RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ))
@ComplexGeometry.originalGraphPlane : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ (ComplexGeometry.GraphComplex r)
@ComplexGeometry.originalGraphPlane_transverse_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.originalGraphPlane Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z)) ↔
    IsUnit (Z.map Complex.im).det
@ComplexGeometry.realGraphInverse : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) → (Fin r → ℝ) × (Fin r → ℝ)
@ComplexGeometry.realGraphPeriod_bijective_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  Function.Bijective (ComplexGeometry.realGraphPeriod Z) ↔ IsUnit (Z.map Complex.im).det
@ComplexGeometry.realMatrixOperator : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →L[ℝ] Fin n → ℝ
@ComplexGeometry.residualLatticeAction : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type u_3} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type u_4} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type u_5} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      ComplexGeometry.ExactLatticeExtension D Λ →
                                        (b : B) → MulAction (↥(MulAction.stabilizer G b)) (V ⧸ Λ)
@ComplexGeometry.residualLatticeFibreTopology : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type u_3} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type u_4} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type u_5} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → TopologicalSpace (ComplexGeometry.ResidualLatticeFibre D Λ K b)
@ComplexGeometry.residualLatticeMk : {B : Type u_1} →
  [inst : TopologicalSpace B] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type u_3} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type u_4} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type u_5} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → V → ComplexGeometry.ResidualLatticeFibre D Λ K b
@ComplexGeometry.toricChartMap : {n : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan n ι) → (i : ι) → (fan.cone i).characterPoint → ComplexGeometry.ToricFanSpace fan
@ComplexGeometry.toricFanAtlas : {n : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan n ι) → ComplexGeometry.Atlas (Fin n → ℂ) (ComplexGeometry.ToricFanSpace fan)
@ComplexGeometry.toricFanTopology : {n : ℕ} →
  {ι : Type u_1} → (fan : ComplexGeometry.SmoothFan n ι) → TopologicalSpace (ComplexGeometry.ToricFanSpace fan)
@ComplexGeometry.toricHeight : {r : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      ComplexGeometry.HeightOneFan fan → ComplexGeometry.ToricFanSpace fan → ℂ
@ComplexGeometry.toricTubeAtlas : {r : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (ρ : ℝ) → ComplexGeometry.Atlas (Fin (r + 1) → ℂ) (ComplexGeometry.ToricTube fan hfan ρ)
@ComplexGeometry.toricTubeTopology : {r : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) → (ρ : ℝ) → TopologicalSpace (ComplexGeometry.ToricTube fan hfan ρ)
@ComplexGeometry.triangleCompactAtlas : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n →
          ComplexGeometry.Atlas ℂ (ComplexGeometry.CompactifiedTriangleQuotient G)
@ComplexGeometry.triangleSphereCoordinate : {G : Type u_1} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n → ComplexGeometry.CompactifiedTriangleQuotient G ≃ₜ RiemannSphere
@ComplexGeometry.vectorAtlas : {B : Type u_1} →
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
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V)
@ComplexManifold.contDiffOn_infty_of_one : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ F] {s : Set E}, IsOpen s → ∀ {f : E → F}, ContDiffOn ℂ 1 f s → ContDiffOn ℂ (↑⊤) f s
```

## Resumed 2026-10-29 (fourth seat: N20) — suppliers of C5-N20 at f627782d + the N20 commit

Output of `#check @name` (`set_option pp.universes true`, importing `Lib.Geometry.Complex.Cusp.RelativeDeformation`) for the 38 names of the N20 record's "exact earlier interface names" and "named source-order prerequisite outputs", plus 19 K5, C5 and complex-structure suppliers the proof uses (`NormalCrossingDeformation.Family`, `TangentToBranches`, `relative_field`, `endpoint_transport`, `Fibre`, `fibreChart*`, `fibreChartedSpace`, `chartAt_fibre`, `fibre_manifold`, `cuspToricCoordinate_smul`, `cuspDrift_unit`, `correctedAction_dense_formula`, `restrictedPeriods`, `ComplexManifold.contMDiffAt_real_of_holomorphic`, `induced_real_isManifold`). 57 names, all resolve (exit 0); output SHA-256 `7bd0956f23387e0d465623032e88163d7bc1bd2b1a371b9ae6df44b1b51bfec8`.

```text
ComplexGeometry.Atlas.{u_1,
  u_2} : (E : Type u_2) →
  [inst : NormedAddCommGroup.{u_2} E] →
    [NormedSpace.{0, u_2} ℂ E] → (X : Type u_1) → [TopologicalSpace.{u_1} X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts.{u_1,
    u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup.{u_2} E] →
    [inst_1 : NormedSpace.{0, u_2} ℂ E] →
      {X : Type u_1} →
        [inst_2 : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, u_2} E X → ChartedSpace.{u_2, u_1} E X
ComplexGeometry.CuspFilling.Correction : ℕ → Type
@ComplexGeometry.CuspFilling.Correction.radius : {g : ℕ} → ComplexGeometry.CuspFilling.Correction g → ℝ
@ComplexGeometry.CuspFilling.Filled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → Type u_1
@ComplexGeometry.CuspFilling.FillingData.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.FillingData.atlas.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    {P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι} →
      {C : ComplexGeometry.CuspFilling.Correction g} →
        {ρ : ℝ} →
          {hρ : LE.le.{0} ρ C.radius} →
            {ε : ℝ} →
              ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε →
                (a : ℝ) →
                  Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                    ComplexGeometry.Atlas.{u_1, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ)
                      (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ
                        hρ)
ComplexGeometry.CuspFilling.PeriodicFan.{u_1} : ℕ → Type u_1 → Type u_1
@ComplexGeometry.CuspFilling.PeriodicFan.block.{u_1} : {g : ℕ} →
  {ι : Type u_1} → ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ
@ComplexGeometry.CuspFilling.denseTorusPoint.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (ρ : ℝ) →
        ↥(ComplexGeometry.ToricOpen g ρ) →
          ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ
@ComplexGeometry.CuspFilling.filledHeight.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ → ↑(Metric.ball.{0} 0 ρ)
@ComplexGeometry.CuspFilling.filledMk.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ →
              ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ
@ComplexGeometry.CuspFilling.periodMatrix : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ →
    ComplexGeometry.CuspFilling.Correction g → ℝ → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ
@ComplexGeometry.CuspFilling.scaledCorrection : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℝ → ComplexGeometry.CuspFilling.Correction g
@ComplexGeometry.CuspFilling.scaledFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (a : ℝ) →
              TopologicalSpace.{u_1}
                (ComplexGeometry.CuspFilling.Filled.{u_1} P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ)
@ComplexGeometry.HolOn.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Set.{u_1} X → Prop
@ComplexGeometry.Smooth.{u_1, u_2, u_3,
    u_4} : {E : Type u_3} →
  [inst : NormedAddCommGroup.{u_3} E] →
    [NormedSpace.{0, u_3} ℝ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup.{u_4} F] →
          [NormedSpace.{0, u_4} ℝ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace.{u_1} X] →
                {Y : Type u_2} →
                  [inst_5 : TopologicalSpace.{u_2} Y] →
                    ChartedSpace.{u_3, u_1} E X → ChartedSpace.{u_4, u_2} F Y → (X → Y) → Prop
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens.{0} (Prod.{0, 0} (Fin r → ℂ) ℂ)
@ComplexGeometry.CuspFilling.perturbation : {g : ℕ} →
  ComplexGeometry.CuspFilling.Correction g → ℂ → Matrix.{0, 0, 0} (Fin g) (Fin g) ℝ
@ComplexGeometry.CuspFilling.margin : {g : ℕ} → Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ → ℝ
@ComplexGeometry.CuspFilling.uniform_radius : ∀ {g : ℕ},
  LT.lt.{0} 0 g →
    ∀ (B : Matrix.{0, 0, 0} (Fin g) (Fin g) ℤ),
      IsUnit.{0} (Matrix.det.{0, 0} B) →
        ∀ (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
          LT.lt.{0} 0 ε →
            LT.lt.{0} 0 (ComplexGeometry.CuspFilling.margin B) ∧
              ∃ ρ,
                LT.lt.{0} 0 ρ ∧
                  LT.lt.{0} ρ C.radius ∧
                    (∀ (q : ℂ),
                        LT.lt.{0} 0 (norm.{0} q) →
                          LT.lt.{0} (norm.{0} q) ρ →
                            LE.le.{0}
                              (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 ε)
                                (norm.{0}
                                  (ComplexGeometry.realMatrixOperator (ComplexGeometry.CuspFilling.perturbation C q))))
                              (ComplexGeometry.CuspFilling.margin B)) ∧
                      ∀ (a : ℝ),
                        Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                          ∀ (q : ℂ),
                            LT.lt.{0} 0 (norm.{0} q) →
                              LT.lt.{0} (norm.{0} q) ρ →
                                (∀ (v : Fin g → ℝ),
                                    LE.le.{0} (HMul.hMul.{0, 0, 0} (ComplexGeometry.CuspFilling.margin B) (norm.{0} v))
                                      (norm.{0}
                                        (Matrix.mulVec.{0, 0, 0}
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))
                                          v))) ∧
                                  LE.le.{0}
                                      (norm.{0}
                                        (ComplexGeometry.realMatrixOperator
                                          (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                            (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q)))))
                                      (HAdd.hAdd.{0, 0, 0}
                                        (norm.{0}
                                          (ComplexGeometry.realMatrixOperator (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})))
                                        (ComplexGeometry.CuspFilling.margin B)) ∧
                                    ∀ (ζ : ℂ),
                                      Eq.{1}
                                          (Complex.exp
                                            (HMul.hMul.{0, 0, 0}
                                              (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I) ζ))
                                          q →
                                        Eq.{1}
                                          (Matrix.map.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.periodMatrix B C a ζ)
                                            Complex.im)
                                          (HSMul.hSMul.{0, 0, 0}
                                            (HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} (Real.log (norm.{0} q)))
                                              (HMul.hMul.{0, 0, 0} 2 Real.pi))
                                            (HAdd.hAdd.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} B Int.cast.{0})
                                              (HSMul.hSMul.{0, 0, 0} a (ComplexGeometry.CuspFilling.perturbation C q))))
@ComplexGeometry.CuspFilling.realPeriodEquiv : {g : ℕ} →
  (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ) →
    IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) →
      ContinuousLinearEquiv.{0, 0, 0, 0} (RingHom.id.{0} ℝ) (Prod.{0, 0} (Fin g → ℝ) (Fin g → ℝ)) (Fin g → ℂ)
@ComplexGeometry.CuspFilling.realPeriodEquiv_formula : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))) (n m : Fin g → ℝ) (v : Fin g → ℂ),
  Eq.{1} ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m))
      (HAdd.hAdd.{0, 0, 0} (fun i => ↑(n i)) (Matrix.mulVec.{0, 0, 0} Q fun i => ↑(m i))) ∧
    Eq.{1} ((ContinuousLinearEquiv.symm.{0, 0, 0, 0} (ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ)) v)
      (Prod.mk.{0, 0}
        (HSub.hSub.{0, 0, 0} (fun i => (v i).re)
          (Matrix.mulVec.{0, 0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.re)
            (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im)))
        (Matrix.mulVec.{0, 0, 0} (Inv.inv.{0} (Matrix.map.{0, 0, 0, 0} Q Complex.im)) fun i => (v i).im))
@ComplexGeometry.CuspFilling.periodLattice : {g : ℕ} →
  Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ → Submodule.{0, 0} ℤ (Fin g → ℂ)
@ComplexGeometry.CuspFilling.periodLattice_full : ∀ {g : ℕ} (Q : Matrix.{0, 0, 0} (Fin g) (Fin g) ℂ)
  (hQ : IsUnit.{0} (Matrix.det.{0, 0} (Matrix.map.{0, 0, 0, 0} Q Complex.im))),
  ∃ (hd : DiscreteTopology.{0} ↥(ComplexGeometry.CuspFilling.periodLattice Q)),
    IsZLattice.{0, 0} ℝ (ComplexGeometry.CuspFilling.periodLattice Q) ∧
      CompactSpace.{0} (HasQuotient.Quotient.{0, 0} (Fin g → ℂ) (ComplexGeometry.CuspFilling.periodLattice Q)) ∧
        ∀ (v : Fin g → ℂ),
          ∃ n m,
            (∀ (i : Fin g),
                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (n i) ∧ Membership.mem.{0, 0} (Set.Icc.{0} 0 1) (m i)) ∧
              Eq.{1}
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q))
                  ((ComplexGeometry.CuspFilling.realPeriodEquiv Q hQ) (Prod.mk.{0, 0} n m)))
                ((Submodule.mkQ.{0, 0} (ComplexGeometry.CuspFilling.periodLattice Q)) v)
@ComplexGeometry.CuspFilling.filledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.Filled.{u_1} P C ρ hρ)
@ComplexGeometry.CuspFilling.filledHeight_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius)
  (x : ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ),
  Eq.{1}
    (↑(ComplexGeometry.CuspFilling.filledHeight.{u_1} P C ρ hρ (ComplexGeometry.CuspFilling.filledMk.{u_1} P C ρ hρ x)))
    (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x)
@ComplexGeometry.CuspFilling.NormalCrossings.{u_1} : {d : ℕ} →
  {X : Type u_1} → [inst : TopologicalSpace.{u_1} X] → ComplexGeometry.Atlas.{u_1, 0} (Fin d → ℂ) X → (X → ℂ) → Prop
@ComplexGeometry.CuspFilling.jointAction.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          LE.le.{0} ρ C.radius →
            (ε : ℝ) →
              MulAction.{0, u_1} (Multiplicative.{0} (Fin g → ℤ))
                (Prod.{u_1, 0}
                  (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
                  ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)))
@ComplexGeometry.CuspFilling.JointFilled.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointFilledTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) →
              ComplexGeometry.CuspFilling.JointFilled.{u_1} P C ρ hρ ε →
                Prod.{0, 0} ↑(Metric.ball.{0} 0 ρ) ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))
@ComplexGeometry.CuspFilling.jointHeightParameter_mk.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius) (ε : ℝ)
  (x :
    Prod.{u_1, 0} (ComplexGeometry.ToricTube.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ρ)
      ↑(Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε))),
  Eq.{1}
    (Prod.mk.{0, 0} (↑(ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).1)
      (ComplexGeometry.CuspFilling.jointHeightParameter.{u_1} P C ρ hρ ε ⟦x⟧).2)
    (Prod.mk.{0, 0} (ComplexGeometry.toricHeight.{u_1} (ComplexGeometry.CuspFilling.PeriodicFan.fan.{u_1} P) ⋯ ↑x.1)
      x.2)
@ComplexGeometry.CuspFilling.JointOpen.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → LE.le.{0} ρ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.jointOpenTopology.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) → TopologicalSpace.{u_1} (ComplexGeometry.CuspFilling.JointOpen.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.filling_exists.{u_1} : ∀ {g : ℕ} {ι : Type u_1} [Countable.{u_1 + 1} ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
  LT.lt.{0} 0 ε →
    ∃ ρ,
      ∃ (hρ : LE.le.{0} ρ C.radius),
        LT.lt.{0} 0 ρ ∧
          LT.lt.{0} ρ C.radius ∧ Nonempty.{u_1 + 1} (ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε)
@ComplexGeometry.CuspFilling.smooth_local_flow.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (p : M),
      ∃ U,
        IsOpen.{u_2} U ∧
          Membership.mem.{u_2, u_2} U p ∧
            ∃ ε,
              LT.lt.{0} 0 ε ∧
                ∃ Φ,
                  ContMDiffOn.{0, u_1, u_1, u_2, u_1, u_1, u_2}
                      (ModelWithCorners.prod.{0, u_1, u_1, 0, 0} (modelWithCornersSelf.{0, u_1} ℝ E)
                        (modelWithCornersSelf.{0, 0} ℝ ℝ))
                      (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) Φ
                      (SProd.sprod.{u_2, 0, u_2} U (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                    (∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} x 0)) x ∧
                            IsMIntegralCurveOn.{u_1, u_1, u_2} (fun t => Φ (Prod.mk.{u_2, 0} x t)) V
                              (Set.Ioo.{0} (Neg.neg.{0} ε) ε)) ∧
                      ∀ (x : M),
                        Membership.mem.{u_2, u_2} U x →
                          ∀ (t : ℝ),
                            Membership.mem.{0, 0} (Set.Ioo.{0} (Neg.neg.{0} ε) ε) t →
                              Membership.mem.{u_2, u_2} U (Φ (Prod.mk.{u_2, 0} x t)) →
                                Eq.{u_2 + 1} (Φ (Prod.mk.{u_2, 0} (Φ (Prod.mk.{u_2, 0} x t)) (Neg.neg.{0} t))) x
@ComplexGeometry.CuspFilling.compact_continuation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℝ E]
  [FiniteDimensional.{0, u_1} ℝ E] {M : Type u_2} [inst_3 : TopologicalSpace.{u_2} M] [T2Space.{u_2} M]
  [SecondCountableTopology.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [inst_7 : IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M]
  (V : (x : M) → TangentSpace.{u_1, 0, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) x),
  (ContMDiff.{0, u_1, u_1, u_2, u_1, u_1, max u_1 u_2} (modelWithCornersSelf.{0, u_1} ℝ E)
      (ModelWithCorners.tangent.{0, u_1, u_1} (modelWithCornersSelf.{0, u_1} ℝ E)) ↑Top.top.{0} fun x => ⟨x, V x⟩) →
    ∀ (a b : ℝ),
      LT.lt.{0} a b →
        ∀ (γ : ℝ → M),
          IsMIntegralCurveOn.{u_1, u_1, u_2} γ V (Set.Ioo.{0} a b) →
            ∀ (K : Set.{u_2} M),
              IsCompact.{u_2} K →
                Set.MapsTo.{0, u_2} γ (Set.Ioo.{0} a b) K →
                  ∃ ε,
                    LT.lt.{0} 0 ε ∧
                      ∃ γ',
                        IsMIntegralCurveOn.{u_1, u_1, u_2} γ' V (Set.Ioo.{0} a (HAdd.hAdd.{0, 0, 0} b ε)) ∧
                          Set.EqOn.{0, u_2} γ γ' (Set.Ioo.{0} a b)
NormalCrossingDeformation.Family.{u_1} : (n : ℕ) →
  (M : Type u_1) →
    [inst : TopologicalSpace.{u_1} M] → [ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] → Type u_1
@NormalCrossingDeformation.TangentToBranches.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M →
          ((x : M) →
              TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x) →
            Prop
@NormalCrossingDeformation.relative_field.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (r₀ r₁ : ℝ),
  LT.lt.{0} 0 r₀ →
    LT.lt.{0} r₀ r₁ →
      ∀ (Omega : Set.{0} ℂ),
        IsOpen.{0} Omega →
          0 ∉ Omega →
            (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆ Omega →
              ∀
                (W :
                  (x : M) →
                    TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x),
                ContMDiffOn.{0, 0, 0, u_1, 0, 0, u_1}
                    (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                    (ModelWithCorners.tangent.{0, 0, 0}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                    (↑Top.top.{0}) (fun x => ⟨x, W x⟩)
                    (Set.preimage.{u_1, 0} (NormalCrossingDeformation.Family.height.{u_1} D) Omega) →
                  (∀ (x : M),
                      Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                        Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (W x)) 1) →
                    (∀ (x : M),
                        Membership.mem.{0, 0} Omega (NormalCrossingDeformation.Family.height.{u_1} D x) →
                          Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (W x)) 0) →
                      ∃ V,
                        (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                            (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                            (ModelWithCorners.tangent.{0, 0, 0}
                              (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                            ↑Top.top.{0} fun x => ⟨x, V x⟩) ∧
                          (∀ (x : M),
                              Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) ∧
                            (∀ (x : M),
                                Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) ∧
                              NormalCrossingDeformation.TangentToBranches.{u_1} D V ∧
                                ∃ U,
                                  IsOpen.{0} U ∧
                                    (Set.ofPred.{0} fun q => LE.le.{0} r₀ (norm.{0} q) ∧ LE.le.{0} (norm.{0} q) r₁) ⊆
                                        U ∧
                                      U ⊆ Omega ∧
                                        ∀ (x : M),
                                          Membership.mem.{0, 0} U (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                            Eq.{1} (V x) (W x)
@NormalCrossingDeformation.endpoint_transport.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [inst_2 :
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (J : Set.{0} ℝ),
  IsOpen.{0} J →
    Set.Icc.{0} 0 1 ⊆ J →
      Set.range.{0, u_1 + 1} (NormalCrossingDeformation.Family.parameter.{u_1} D) ⊆ J →
        ∀ (rho : ℝ),
          LT.lt.{0} 0 rho →
            (∀ (x : M), LT.lt.{0} (norm.{0} (NormalCrossingDeformation.Family.height.{u_1} D x)) rho) →
              (∀ (K : Set.{0} ℂ),
                  IsCompact.{0} K →
                    K ⊆ Metric.ball.{0} 0 rho →
                      IsCompact.{u_1}
                        (Set.ofPred.{u_1} fun x =>
                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1)
                              (NormalCrossingDeformation.Family.parameter.{u_1} D x) ∧
                            Membership.mem.{0, 0} K (NormalCrossingDeformation.Family.height.{u_1} D x))) →
                ∀
                  (V :
                    (x : M) →
                      TangentSpace.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                        x),
                  (ContMDiff.{0, 0, 0, u_1, 0, 0, u_1}
                      (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n))
                      (ModelWithCorners.tangent.{0, 0, 0}
                        (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)))
                      ↑Top.top.{0} fun x => ⟨x, V x⟩) →
                    (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.parameter.{u_1} D) x) (V x)) 1) →
                      (∀ (x : M), Eq.{1} ((mfderiv% (NormalCrossingDeformation.Family.height.{u_1} D) x) (V x)) 0) →
                        NormalCrossingDeformation.TangentToBranches.{u_1} D V →
                          ∀
                            (W :
                              (x : M) →
                                TangentSpace.{0, 0, 0, u_1}
                                  (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) x)
                            (A : Set.{0} ℂ),
                            (∀ (x : M),
                                Membership.mem.{0, 0} A (NormalCrossingDeformation.Family.height.{u_1} D x) →
                                  Eq.{1} (V x) (W x)) →
                              ∃ F,
                                (∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D ↑(F x))
                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                  ∀ (x : NormalCrossingDeformation.Fibre.{u_1} D 0),
                                    ∃ g,
                                      Eq.{u_1 + 1} (g 0) ↑x ∧
                                        Eq.{u_1 + 1} (g 1) ↑(F x) ∧
                                          IsMIntegralCurveOn.{0, 0, u_1} g V (Set.Icc.{0} 0 1) ∧
                                            (∀ (t : ℝ),
                                                Membership.mem.{0, 0} (Set.Icc.{0} 0 1) t →
                                                  Eq.{1} (NormalCrossingDeformation.Family.parameter.{u_1} D (g t)) t ∧
                                                    Eq.{1} (NormalCrossingDeformation.Family.height.{u_1} D (g t))
                                                      (NormalCrossingDeformation.Family.height.{u_1} D ↑x)) ∧
                                              (Membership.mem.{0, 0} A
                                                    (NormalCrossingDeformation.Family.height.{u_1} D ↑x) →
                                                  IsMIntegralCurveOn.{0, 0, u_1} g W (Set.Icc.{0} 0 1)) ∧
                                                ∀ (y : M) (i : Fin n),
                                                  Membership.mem.{0, 0}
                                                      (NormalCrossingDeformation.Family.coordinates.{u_1} D y) i →
                                                    ∀ (a : ℝ),
                                                      Membership.mem.{0, 0} (Set.Icc.{0} 0 1) a →
                                                        ∀ (b : ℝ),
                                                          Membership.mem.{0, 0} (Set.Icc.{0} 0 1) b →
                                                            Set.MapsTo.{0, u_1} g (Set.uIcc.{0} a b)
                                                                (PartialEquiv.source.{u_1, 0}
                                                                  (PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                      u_1, 0}
                                                                    (NormalCrossingDeformation.Family.charts.{u_1} D
                                                                      y))) →
                                                              (Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g a)).1
                                                                    i)
                                                                  0 ↔
                                                                Eq.{1}
                                                                  ((↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0,
                                                                              u_1, 0}
                                                                            (NormalCrossingDeformation.Family.charts.{u_1}
                                                                              D y))
                                                                        (g b)).1
                                                                    i)
                                                                  0)
@NormalCrossingDeformation.Fibre.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        NormalCrossingDeformation.Family.{u_1} n M → ℝ → Type u_1
@NormalCrossingDeformation.fibreChart.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) →
            NormalCrossingDeformation.Fibre.{u_1} D a →
              OpenPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.Fibre.{u_1} D a) (Fin n → ℂ)
@NormalCrossingDeformation.fibreChart_source.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ)
  (x : NormalCrossingDeformation.Fibre.{u_1} D a),
  Eq.{u_1 + 1}
    (PartialEquiv.source.{u_1, 0}
      (PartialHomeomorph.toPartialEquiv.{u_1, 0}
        (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.fibreChart.{u_1} D a x))))
    (Set.ofPred.{u_1} fun y =>
      Membership.mem.{u_1, u_1}
        (PartialEquiv.source.{u_1, 0}
          (PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0, u_1, 0}
            (NormalCrossingDeformation.Family.charts.{u_1} D ↑x)))
        ↑y)
@NormalCrossingDeformation.fibreChart_target.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ)
  (x : NormalCrossingDeformation.Fibre.{u_1} D a),
  Eq.{1}
    (PartialEquiv.target.{u_1, 0}
      (PartialHomeomorph.toPartialEquiv.{u_1, 0}
        (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.fibreChart.{u_1} D a x))))
    (Set.ofPred.{0} fun w =>
      Membership.mem.{0, 0}
        (PartialEquiv.target.{u_1, 0}
          (PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0, u_1, 0}
            (NormalCrossingDeformation.Family.charts.{u_1} D ↑x)))
        (Prod.mk.{0, 0} w a))
@NormalCrossingDeformation.fibreChart_apply.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ)
  (x y : NormalCrossingDeformation.Fibre.{u_1} D a),
  Eq.{1} (↑(NormalCrossingDeformation.fibreChart.{u_1} D a x) y)
    (↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0, u_1, 0} (NormalCrossingDeformation.Family.charts.{u_1} D ↑x))
        ↑y).1
@NormalCrossingDeformation.fibreChart_symm.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ)
  (x : NormalCrossingDeformation.Fibre.{u_1} D a) (w : Fin n → ℂ),
  Membership.mem.{0, 0}
      (PartialEquiv.target.{u_1, 0}
        (PartialHomeomorph.toPartialEquiv.{u_1, 0}
          (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} (NormalCrossingDeformation.fibreChart.{u_1} D a x))))
      w →
    Eq.{u_1 + 1} (↑(↑(OpenPartialHomeomorph.symm.{u_1, 0} (NormalCrossingDeformation.fibreChart.{u_1} D a x)) w))
      (↑(PartialDiffeomorph.toPartialEquiv.{0, 0, 0, 0, 0, 0, u_1}
            (PartialDiffeomorph.symm.{0, 0, 0, 0, 0, u_1, 0} (NormalCrossingDeformation.Family.charts.{u_1} D ↑x)))
        (Prod.mk.{0, 0} w a))
@NormalCrossingDeformation.fibreChartedSpace.{u_1} : {n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace.{u_1} M] →
      [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M] →
        (D : NormalCrossingDeformation.Family.{u_1} n M) →
          (a : ℝ) → ChartedSpace.{0, u_1} (Fin n → ℂ) (NormalCrossingDeformation.Fibre.{u_1} D a)
@NormalCrossingDeformation.chartAt_fibre.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ)
  (x : NormalCrossingDeformation.Fibre.{u_1} D a),
  Eq.{u_1 + 1} (chartAt.{0, u_1} (Fin n → ℂ) x) (NormalCrossingDeformation.fibreChart.{u_1} D a x)
@NormalCrossingDeformation.fibre_manifold.{u_1} : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace.{u_1} M]
  [inst_1 : ChartedSpace.{0, u_1} (NormalCrossingDeformation.Model n) M]
  [IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (NormalCrossingDeformation.Model n)) (↑Top.top.{0}) M]
  [T2Space.{u_1} M] [SecondCountableTopology.{u_1} M] (D : NormalCrossingDeformation.Family.{u_1} n M) (a : ℝ),
  IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (Fin n → ℂ)) (↑Top.top.{0})
    (NormalCrossingDeformation.Fibre.{u_1} D a)
@ComplexGeometry.cuspToricCoordinate_smul : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r) (ell : Fin r → ℤ)
  (p : ↥(ComplexGeometry.ToricOpen r D.radius)),
  Eq.{1} (ComplexGeometry.cuspToricCoordinate D (HSMul.hSMul.{0, 0, 0} (Multiplicative.ofAdd.{0} ell) p))
    (HAdd.hAdd.{0, 0, 0} (ComplexGeometry.cuspToricCoordinate D p) fun j => ↑(ell j))
@ComplexGeometry.cuspDrift_unit : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r) (q : ℂ),
  LT.lt.{0} 0 (norm.{0} q) →
    LT.lt.{0} (norm.{0} q) D.radius → IsUnit.{0} (Matrix.det.{0, 0} (ComplexGeometry.cuspDrift D q))
@ComplexGeometry.CuspFilling.correctedAction_dense_formula.{u_1} : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : LE.le.{0} ρ C.radius) (m : Fin g → ℤ) (p : ↥(ComplexGeometry.ToricOpen g ρ)),
  Eq.{u_1 + 1}
    (HSMul.hSMul.{0, u_1, u_1} (Multiplicative.ofAdd.{0} m) (ComplexGeometry.CuspFilling.denseTorusPoint.{u_1} P ρ p))
    (ComplexGeometry.CuspFilling.denseTorusPoint.{u_1} P ρ
      (Subtype.mk.{1}
        (Prod.mk.{0, 0}
          (fun j =>
            HMul.hMul.{0, 0, 0}
              (HMul.hMul.{0, 0, 0} ((↑p).1 j)
                (HPow.hPow.{0, 0, 0} (↑p).2
                  (Matrix.mulVec.{0, 0, 0} (ComplexGeometry.CuspFilling.PeriodicFan.block.{u_1} P) m j)))
              (Complex.exp
                (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑Real.pi) Complex.I)
                  (Matrix.mulVec.{0, 0, 0} (C.value (↑p).2) (fun i => ↑(m i)) j))))
          (↑p).2)
        ⋯))
@ComplexGeometry.CuspFilling.restrictedPeriods.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan.{u_1} g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) →
              ComplexGeometry.CuspFilling.FillingData.{u_1} P C ρ hρ ε →
                (a : ℝ) →
                  Membership.mem.{0, 0} (Set.Icc.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) a →
                    ComplexGeometry.CuspPeriodData g
@ComplexManifold.contMDiffAt_real_of_holomorphic.{u_1, u_2, u_3,
    u_4} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℂ E]
  [inst_2 : NormedSpace.{0, u_1} ℝ E] [IsScalarTower.{0, 0, u_1} ℝ ℂ E] [FiniteDimensional.{0, u_1} ℂ E] {F : Type u_2}
  [inst_5 : NormedAddCommGroup.{u_2} F] [inst_6 : NormedSpace.{0, u_2} ℂ F] [inst_7 : NormedSpace.{0, u_2} ℝ F]
  [IsScalarTower.{0, 0, u_2} ℝ ℂ F] [FiniteDimensional.{0, u_2} ℂ F] {M : Type u_3} [inst_10 : TopologicalSpace.{u_3} M]
  [inst_11 : ChartedSpace.{u_1, u_3} E M] {N : Type u_4} [inst_12 : TopologicalSpace.{u_4} N]
  [inst_13 : ChartedSpace.{u_2, u_4} F N] {f : M → N} {x : M},
  ContMDiffAt.{0, u_1, u_1, u_3, u_2, u_2, u_4} (modelWithCornersSelf.{0, u_1} ℂ E) (modelWithCornersSelf.{0, u_2} ℂ F)
      1 f x →
    ContMDiffAt.{0, u_1, u_1, u_3, u_2, u_2, u_4} (modelWithCornersSelf.{0, u_1} ℝ E)
      (modelWithCornersSelf.{0, u_2} ℝ F) (↑Top.top.{0}) f x
@ComplexManifold.induced_real_isManifold.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E] [inst_1 : NormedSpace.{0, u_1} ℂ E]
  [inst_2 : NormedSpace.{0, u_1} ℝ E] [IsScalarTower.{0, 0, u_1} ℝ ℂ E] [FiniteDimensional.{0, u_1} ℂ E] {M : Type u_2}
  [inst_5 : TopologicalSpace.{u_2} M] [inst_6 : ChartedSpace.{u_1, u_2} E M]
  [IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℂ E) 1 M],
  IsManifold.{0, u_1, u_1, u_2} (modelWithCornersSelf.{0, u_1} ℝ E) (↑Top.top.{0}) M
```

## Fifth seat (2026-10-29): actual supplier signatures at `75971594` (+ `392aaa07`, Unused only)

Every name in the `dependencies` fields (exact earlier interface names, existing HEAD declarations, proof construction, definition-body inputs) of N16a, N16, N21a–N21d, N22, N24, N28, N31, N32, N38, N39 and the native application, minus their own outputs, plus K5 `relative_field`/`endpoint_transport` and the N20 outputs/helpers: 318 declaration names resolve (`lake env lean`, `pp.proofs false`); the 26 node identifiers `N03` … `N38` listed in the records' source-edge fields are not declarations and were wrongly included in the probe, where they fail (corrected 2026-10-30). Note: `Center.lean` lists six modules (`CuspTopology`, `NaturalCusp`, `CuspIntegralPlane`, `CuspBase`, `ClosedCuspEnd`, `CuspObstruction`) inside its module docstring, so `import Center` does not import them; the probe imports them explicitly.

```text
@AddCircle : {𝕜 : Type u_1} → [AddCommGroup 𝕜] → 𝕜 → Type u_1
@AddCommGroup.toAddCommMonoid : {G : Type u_1} → [self : AddCommGroup G] → AddCommMonoid G
@AddCommGroup.toAddGroup : {G : Type u_1} → [self : AddCommGroup G] → AddGroup G
AddCommGroup.toIntModule : (M : Type u_1) → [inst : AddCommGroup M] → Module ℤ M
@AddCommMonoidWithOne.toAddMonoidWithOne : {R : Type u_1} → [self : AddCommMonoidWithOne R] → AddMonoidWithOne R
@AddGroupWithOne.toAddGroup : {R : Type u_1} → [self : AddGroupWithOne R] → AddGroup R
@AddMonoidWithOne.toNatCast : {R : Type u_1} → [self : AddMonoidWithOne R] → NatCast R
@AddSubgroup.zmultiples : {G : Type u_1} → [inst : AddGroup G] → G → AddSubgroup G
And : Prop → Prop → Prop
false : Bool
Center.Native.AnalyticRealization : Center.Native.ClosedCenter → Type
@Center.Native.AnalyticRealization.chartedSpace : {X : Center.Native.ClosedCenter} →
  Center.Native.AnalyticRealization X → ChartedSpace (EuclideanSpace ℂ (Fin 3)) (X.Space 0)
Center.Native.BaseOrbifold : Type
Center.Native.ClosedCenter.Space : Center.Native.ClosedCenter → ℤ → Type
Center.Native.ClosedCenter.topologicalSpace : (self : Center.Native.ClosedCenter) →
  (ℓ : ℤ) → TopologicalSpace (self.Space ℓ)
Center.Native.Collar : Set ℝ
Center.Native.CompactBase : Type
Center.Native.Complex.AdmissibleConstant : ℂ → Prop
Center.Native.Complex.C5CorrectedFilling : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
@Center.Native.Complex.C5CorrectedFilling.Space : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.C5CorrectedFilling c hc → Type
@Center.Native.Complex.C5CorrectedFilling.atlas : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → ComplexGeometry.Atlas (Fin 3 → ℂ) self.Space
@Center.Native.Complex.C5CorrectedFilling.height : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → self.Space → ↑(Metric.ball 0 self.radius)
@Center.Native.Complex.C5CorrectedFilling.holomorphic_height : ∀ {c : ℂ}
  {hc : Center.Native.Complex.AdmissibleConstant c} (self : Center.Native.Complex.C5CorrectedFilling c hc),
  ComplexGeometry.Hol self.atlas.charts ComplexGeometry.complexCharts fun x => ↑(self.height x)
@Center.Native.Complex.C5CorrectedFilling.punctured : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) →
      { x // ↑(self.height x) ≠ 0 } ≃ₜ { q // ‖Center.Native.Complex.correctedCuspHeight hc q‖ < self.radius }
@Center.Native.Complex.C5CorrectedFilling.radius : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.C5CorrectedFilling c hc → ℝ
@Center.Native.Complex.C5CorrectedFilling.smaller : ∀ {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
  (self : Center.Native.Complex.C5CorrectedFilling c hc),
  self.radius < (Center.Native.Complex.nativeCuspPeriodData c hc).radius
@Center.Native.Complex.C5CorrectedFilling.topology : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (self : Center.Native.Complex.C5CorrectedFilling c hc) → TopologicalSpace self.Space
Center.Native.Complex.CuspFilling.compactBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.CompactBase
Center.Native.Complex.CuspFilling.naturalCapAtlas : ComplexGeometry.Atlas (Fin 3 → ℂ) Center.Native.ToricCap.Cap
Center.Native.Complex.NativeAnnularParameters : ℂ → Type
@Center.Native.Complex.NativeAnnularParameters.R : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeAnnularParameters.inner : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeAnnularParameters.outer : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → ℝ
@Center.Native.Complex.NativeAnnularParameters.outer_less_one : ∀ {c : ℂ}
  (self : Center.Native.Complex.NativeAnnularParameters c), self.outer < 1
@Center.Native.Complex.NativeBoundaryAnnulus : {c : ℂ} → Center.Native.Complex.NativeAnnularParameters c → Type
Center.Native.Complex.NativeFilledNeighborhood : ℝ → Type
Center.Native.Complex.NativeMarkedCuspReceipt : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type
@Center.Native.Complex.NativeMarkedCuspReceipt.annulus : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.NativeMarkedCuspReceipt c hc → Center.Native.Complex.NativeAnnularParameters c
Center.Native.Complex.admissibleConstant_nonempty_open : {c | Center.Native.Complex.AdmissibleConstant c}.Nonempty ∧
  IsOpen {c | Center.Native.Complex.AdmissibleConstant c} ∧
    ∀ (c : ℂ),
      Center.Native.Complex.AdmissibleConstant c → ∃ d, Center.Native.Complex.AdmissibleConstant d ∧ d.im < c.im
Center.Native.Complex.constructedOpenAtlas : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ
@Center.Native.Complex.nativeAnnularCollar : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    Center.Native.Complex.NativeBoundaryAnnulus P → Center.Native.ToricCap.Cap
@Center.Native.Complex.nativeAnnularEmbedding : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    Center.Native.Complex.NativeBoundaryAnnulus P → Center.Native.OpenCenter
@Center.Native.Complex.nativeBoundaryComparison : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    Center.Native.Complex.AdmissibleConstant c →
      Center.Native.Complex.NativeBoundaryAnnulus P ≃ₜ Center.Native.Complex.NativeBoundaryAnnulus P
Center.Native.Complex.nativeBoundaryDelta : ℂ → ℝ → ℝ → ℝ → Center.Native.E 4
Center.Native.Complex.nativeBoundaryMk : ℝ → Center.Native.E 4 → Center.Native.MappingTorus
@Center.Native.Complex.nativeBoundaryTranslation : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    Center.Native.Complex.AdmissibleConstant c →
      ↑(Set.Ioo P.inner P.outer) →
        ComplexGeometry.TranslationSection Center.Native.Complex.nativeFullLattice
          Center.Native.Complex.nativePeripheralLinear Center.Native.Complex.nativePeripheralLattice
@Center.Native.Complex.nativeBoundaryTranslationLift : {c : ℂ} →
  (P : Center.Native.Complex.NativeAnnularParameters c) →
    (hc : Center.Native.Complex.AdmissibleConstant c) →
      (r : ↑(Set.Ioo P.inner P.outer)) →
        ComplexGeometry.TranslationLift Center.Native.Complex.nativeFullLattice
          Center.Native.Complex.nativePeripheralLinear Center.Native.Complex.nativePeripheralLattice
          (Center.Native.Complex.nativeBoundaryTranslation P hc r)
Center.Native.Complex.nativeCuspPeriodData : (c : ℂ) →
  Center.Native.Complex.AdmissibleConstant c → ComplexGeometry.CuspPeriodData 2
Center.Native.Complex.nativeCuspPolynomial : ℂ → Fin 4 → ℂ
Center.Native.Complex.nativeFilledNeighborhoodTopology : (ρ : ℝ) →
  TopologicalSpace (Center.Native.Complex.NativeFilledNeighborhood ρ)
Center.Native.Complex.nativeFullLattice : Submodule ℤ (Center.Native.E 4)
Center.Native.Complex.nativeFullLattice_discrete : DiscreteTopology ↥Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFullLattice_full : IsZLattice ℝ Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeLogPeriodMap : ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ
Center.Native.Complex.nativePeripheralLattice : ∀ (x : Center.Native.E 4),
  x ∈ Center.Native.Complex.nativeFullLattice ↔
    Center.Native.Complex.nativePeripheralLinear x ∈ Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativePeripheralLinear : Center.Native.E 4 ≃L[ℝ] Center.Native.E 4
Center.Native.Complex.nativeQ : ℝ → ℝ → ℝ → ℂ
Center.Native.Complex.nativeRadialBaseChange : ℝ → ℂ → ℂ
Center.Native.Complex.nativeRealCoinvariantEquiv : ComplexGeometry.TranslationCoinvariants
    Center.Native.Complex.nativeFullLattice Center.Native.Complex.nativePeripheralLinear
    Center.Native.Complex.nativePeripheralLattice ≃ₗ[ℤ]
  Fin 2 → ℤ
Center.Native.Complex.nativeS : ℝ → ℝ → ℝ → ℂ
Center.Native.Complex.nativeSigma : ℝ → ℝ → ℂ
Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)
Center.Native.CuspCapData.capInclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → D.Cap → D.Glued ℓ
Center.Native.CuspCapData.capProjection : (self : Center.Native.CuspCapData) → self.Cap → Center.Native.CompactBase
Center.Native.CuspCapData.cuspEnd : Center.Native.CuspCapData →
  Center.Native.MappingTorus × ↑Center.Native.Collar → Center.Native.OpenCenter
Center.Native.CuspCapData.cuspEnd_isOpenEmbedding : ∀ (self : Center.Native.CuspCapData),
  Topology.IsOpenEmbedding self.cuspEnd
Center.Native.CuspCapData.inclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → Center.Native.OpenCenter → D.Glued ℓ
Center.Native.CuspCapData.isClosed_inner : ∀ (self : Center.Native.CuspCapData),
  IsClosed (self.cuspEnd '' {q | ↑q.2 ≤ 1 / 2})
Center.Native.E : ℕ → Type
@Center.Native.Homeomorph.instMulActionSelf : {X : Type u_1} → [inst : TopologicalSpace X] → MulAction (X ≃ₜ X) X
Center.Native.HoroTotal : ℝ → Type
@Center.Native.LatticeData.DeckGroup : {n : ℕ} →
  Center.Native.LatticeData n → Subgroup (Center.Native.Total n ≃ₜ Center.Native.Total n)
@Center.Native.LatticeData.instMulActionSubtypeHomeomorphTotalMemSubgroupDeckGroup : {n : ℕ} →
  (D : Center.Native.LatticeData n) → MulAction (↥D.DeckGroup) (Center.Native.Total n)
Center.Native.MappingTorus : Type
Center.Native.OpenCenter : Type
Center.Native.ToricCap.Cap : Type
Center.Native.ToricCap.Deck : Type
Center.Native.ToricCap.Threefold : Type
Center.Native.ToricCap.Tube : Type
Center.Native.ToricCap.capHeight : Center.Native.ToricCap.Cap → ℂ
Center.Native.ToricCap.capHeight_collar_mk : ∀ (x : Fin 4 → ℝ) (s : ℝ) (r : ↑Center.Native.Collar),
  Center.Native.ToricCap.capHeight (Center.Native.ToricCap.collar (Quotient.mk'' (Center.Native.toTorus x, s), r)) =
    Complex.exp (Center.Native.ToricCap.logHeight s ↑r)
Center.Native.ToricCap.collar : Center.Native.MappingTorus × ↑Center.Native.Collar → Center.Native.ToricCap.Cap
Center.Native.ToricCap.instMulActionDeckTube : MulAction Center.Native.ToricCap.Deck Center.Native.ToricCap.Tube
Center.Native.ToricCap.instTopologicalSpaceThreefold : TopologicalSpace Center.Native.ToricCap.Threefold
Center.Native.ToricCap.logHeight : ℝ → ℝ → ℂ
Center.Native.ToricCap.norm_capHeight_collar : ∀ (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  ‖Center.Native.ToricCap.capHeight (Center.Native.ToricCap.collar q)‖ = ↑q.2
Center.Native.ToricCap.tubeSet : Set Center.Native.ToricCap.Threefold
Center.Native.Torus : ℕ → Type
Center.Native.Total : ℕ → Type
Center.Native.baseProjection : Center.Native.OpenCenter → Center.Native.BaseOrbifold
Center.Native.closedCenter : Center.Native.ClosedCenter
Center.Native.cuspCoord : UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.cuspEndHomeo : (R : ℝ) →
  0 < R → Center.Native.CuspEnd R ≃ₜ Center.Native.MappingTorus × ↑Center.Native.Collar
Center.Native.cuspEndMk : (R : ℝ) → Center.Native.HoroTotal R → Center.Native.CuspEnd R
Center.Native.cuspEndMk_surjective : ∀ (R : ℝ), Function.Surjective (Center.Native.cuspEndMk R)
Center.Native.cuspEndParam_apply : ∀ (R : ℝ) (hR : 0 < R) (p : Center.Native.HoroTotal R),
  Center.Native.cuspEndParam R hR p = (Quotient.mk'' (Center.Native.cuspData ↑p), ⟨R / Center.Native.cuspHeight ↑p, ⋯⟩)
Center.Native.cuspEnd_cuspEndHomeo : ∀ (R : ℝ) (hR : 0 < R) (p : Center.Native.HoroTotal R),
  Center.Native.cuspEnd R hR ((Center.Native.cuspEndHomeo R hR) (Center.Native.cuspEndMk R p)) =
    Center.Native.openCenterMk ↑p
Center.Native.cuspPoint : Center.Native.CompactBase
Center.Native.glueAction : Multiplicative ℤ →* Center.Native.Torus 4 × ℝ ≃ₜ Center.Native.Torus 4 × ℝ
Center.Native.im_cuspCoord_horoPoint : ∀ (R : ℝ) (hR : 0 < R) (s : ℝ) (t : ↑Center.Native.Collar),
  (Center.Native.cuspCoord (Center.Native.horoPoint R hR s t)).im = R / ↑t
Center.Native.instMulActionΓUpperHalfPlane : MulAction Center.Native.Γ UpperHalfPlane
Center.Native.openCenterMk : Center.Native.Total 4 → Center.Native.OpenCenter
Center.Native.paperData : Center.Native.LatticeData 4
Center.Native.toricCuspCap : Center.Native.CuspCapData
Center.Native.toricProjection : (ℓ : ℤ) → Center.Native.ToricClosed ℓ → Center.Native.CompactBase
Center.Native.Γ : Type
@Collar.extendHomeomorph : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        (i : X → Y) →
          Topology.IsOpenEmbedding i → (C : Set X) → IsClosed (i '' C) → (φ : X ≃ₜ X) → (∀ x ∉ C, φ x = x) → Y ≃ₜ Y
@Collar.extendMap_apply : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  (i : X → Y) (hi : Topology.IsOpenEmbedding i) (φ : X → X) (x : X), Collar.extendMap i hi φ (i x) = i (φ x)
@Collar.extendMap_of_not_mem_image : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (i : X → Y) (hi : Topology.IsOpenEmbedding i) (φ : X → X) (C : Set X),
  (∀ x ∉ C, φ x = x) → ∀ {y : Y}, y ∉ i '' C → Collar.extendMap i hi φ y = y
@Collar.symm_apply_of_not_mem : ∀ {X : Type u_1} [inst : TopologicalSpace X] {C : Set X} (φ : X ≃ₜ X),
  (∀ x ∉ C, φ x = x) → ∀ x ∉ C, φ.symm x = x
CommCStarAlgebra.toNonUnitalCommCStarAlgebra : (A : Type u_1) → [CommCStarAlgebra A] → NonUnitalCommCStarAlgebra A
@CommCStarAlgebra.toNormedCommRing : {A : Type u_1} → [self : CommCStarAlgebra A] → NormedCommRing A
@CommRing.toRing : {α : Type u_1} → [self : CommRing α] → Ring α
CompactSpace : (X : Type u_1) → [TopologicalSpace X] → Prop
ℂ : Type
Complex.instNorm : Norm ℂ
Complex.instNormedAddCommGroup : NormedAddCommGroup ℂ
Complex.instNormedField : NormedField ℂ
Complex.instZero : Zero ℂ
Complex.norm_exp : ∀ (z : ℂ), ‖Complex.exp z‖ = Real.exp z.re
@Complex.ofReal_ne_zero : ∀ {z : ℝ}, ↑z ≠ 0 ↔ z ≠ 0
ComplexGeometry.Atlas : (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u_1) → [TopologicalSpace X] → Type (max u_1 u_2)
@ComplexGeometry.Atlas.charts : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {X : Type u_1} → [inst_2 : TopologicalSpace X] → ComplexGeometry.Atlas E X → ChartedSpace E X
@ComplexGeometry.Bihol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
@ComplexGeometry.CuspFilling.CrossingAt : {d : ℕ} →
  {X : Type u_1} → [inst : TopologicalSpace X] → ComplexGeometry.Atlas (Fin d → ℂ) X → (X → ℂ) → X → ℕ → Prop
@ComplexGeometry.CuspFilling.FillingData.coherent_joint : ∀ {g : ℕ} {ι : Type u_1} [Countable ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (ε : ℝ) (A : ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε),
  ∃ J,
    IsManifold (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ)) (↑⊤)
        (ComplexGeometry.CuspFilling.JointOpen P C ρ hρ ε) ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ))
          (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ)) (↑⊤)
          (ComplexGeometry.CuspFilling.jointProjection P C ρ hρ ε) ∧
        ∀ (x : ComplexGeometry.CuspFilling.JointOpen P C ρ hρ ε),
          ∃ e,
            x ∈ e.source ∧
              ContMDiffOn (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ))
                  (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ)) (↑⊤) (↑e) e.source ∧
                ContMDiffOn (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ))
                    (modelWithCornersSelf ℝ ((Fin (g + 1) → ℂ) × ℝ)) (↑⊤) (↑e.symm) e.target ∧
                  ∀ y ∈ e.source,
                    ↑(ComplexGeometry.CuspFilling.jointHeightParameter P C ρ hρ ε ↑y).1 = ∏ i, (↑e y).1 i ∧
                      ↑(ComplexGeometry.CuspFilling.jointHeightParameter P C ρ hρ ε ↑y).2 = (↑e y).2
@ComplexGeometry.CuspFilling.denseTorusPoint_localBiholomorphic : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (ρ : ℝ),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ ((Fin g → ℂ) × ℂ)) (modelWithCornersSelf ℂ (Fin (g + 1) → ℂ)) 1
    (ComplexGeometry.CuspFilling.denseTorusPoint P ρ)
@ComplexGeometry.CuspFilling.jointProjection : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : ρ ≤ C.radius) →
            (ε : ℝ) →
              ComplexGeometry.ToricTube P.fan ⋯ ρ × ↥{ carrier := Set.Ioo (-ε) (1 + ε), is_open' := ⋯ } →
                ComplexGeometry.CuspFilling.JointOpen P C ρ hρ ε
@ComplexGeometry.CuspFilling.realPeriodPoint : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : ρ ≤ C.radius) →
            (a : ℝ) →
              (ζ : ℂ) →
                ‖Complex.exp (2 * ↑Real.pi * Complex.I * ζ)‖ < ρ →
                  (Fin g → ℝ) →
                    (Fin g → ℝ) →
                      ComplexGeometry.CuspFilling.Filled P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
@ComplexGeometry.CuspFilling.relative_filled_deformation : ∀ {g : ℕ} {ι : Type u_1} [Countable ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (ε : ℝ) (hε : 0 < ε) (A : ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε) (r s : ℝ),
  0 < r →
    r < s →
      s < ρ →
        ∃ D,
          ComplexGeometry.Smooth (A.atlas 0 ⋯).charts (A.atlas 1 ⋯).charts ⇑D ∧
            ComplexGeometry.Smooth (A.atlas 1 ⋯).charts (A.atlas 0 ⋯).charts ⇑D.symm ∧
              (∀ (x : ComplexGeometry.CuspFilling.Filled P (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ),
                  ↑(ComplexGeometry.CuspFilling.filledHeight P (ComplexGeometry.CuspFilling.scaledCorrection C 1) ρ hρ
                        (D x)) =
                    ↑(ComplexGeometry.CuspFilling.filledHeight P (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ
                        x)) ∧
                (∀ (x : ComplexGeometry.CuspFilling.Filled P (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ)
                    (k : ℕ),
                    ComplexGeometry.CuspFilling.CrossingAt (A.atlas 0 ⋯)
                        (fun y =>
                          ↑(ComplexGeometry.CuspFilling.filledHeight P
                              (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ y))
                        x k ↔
                      ComplexGeometry.CuspFilling.CrossingAt (A.atlas 1 ⋯)
                        (fun y =>
                          ↑(ComplexGeometry.CuspFilling.filledHeight P
                              (ComplexGeometry.CuspFilling.scaledCorrection C 1) ρ hρ y))
                        (D x) k) ∧
                  ∀ (ζ : ℂ) (hζ : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ζ)‖ < ρ),
                    ‖Complex.exp (2 * ↑Real.pi * Complex.I * ζ)‖ ∈ Set.Icc r s →
                      ∀ (n m : Fin g → ℝ),
                        D (ComplexGeometry.CuspFilling.realPeriodPoint P C ρ hρ 0 ζ hζ n m) =
                          ComplexGeometry.CuspFilling.realPeriodPoint P C ρ hρ 1 ζ hζ n m
@ComplexGeometry.CuspPeriodData.radius : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℝ
@ComplexGeometry.CuspToricQuotient : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Type
@ComplexGeometry.Hol : {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type u_4} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u_1} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type u_2} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
@ComplexGeometry.RealForm.embed : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] → [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → V →L[ℝ] W
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens ((Fin r → ℂ) × ℂ)
@ComplexGeometry.TranslationCoinvariants : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → Type u_1
@ComplexGeometry.cuspToricMk : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ↥(ComplexGeometry.ToricOpen r D.radius) → ComplexGeometry.CuspToricQuotient D
@ComplexGeometry.cuspToricQuotientTopology : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → TopologicalSpace (ComplexGeometry.CuspToricQuotient D)
@ComplexGeometry.latticeDifference : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → ↥Λ →ₗ[ℤ] ↥Λ
@ComplexGeometry.restrictedAtlas : {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {B : Type u_1} →
        [inst_2 : TopologicalSpace B] →
          ComplexGeometry.Atlas E B → (U : TopologicalSpace.Opens B) → ComplexGeometry.Atlas E ↥U
@ComplexGeometry.translationClass : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      [FiniteDimensional ℝ V] →
        (Λ : Submodule ℤ V) →
          [inst_3 : DiscreteTopology ↥Λ] →
            [IsZLattice ℝ Λ] →
              (M : V ≃L[ℝ] V) →
                (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
                  ComplexGeometry.TranslationSection Λ M hM → ComplexGeometry.TranslationCoinvariants Λ M hM
@ComplexGeometry.translationDefect : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
            (σ : ComplexGeometry.TranslationSection Λ M hM) → ComplexGeometry.TranslationLift Λ M hM σ → ↥Λ
ConnectedSpace : (α : Type u_1) → [TopologicalSpace α] → Prop
@Continuous : {X : Type u_1} → {Y : Type u_2} → [TopologicalSpace X] → [TopologicalSpace Y] → (X → Y) → Prop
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
@DFinsupp.instEquivLikeLinearEquiv : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        (σ : R →+* S) →
          {σ' : S →+* R} →
            [inst_2 : RingHomInvPair σ σ'] →
              [inst_3 : RingHomInvPair σ' σ] →
                (M : Type u_3) →
                  (M₂ : Type u_4) →
                    [inst_4 : AddCommMonoid M] →
                      [inst_5 : AddCommMonoid M₂] →
                        [inst_6 : Module R M] → [inst_7 : Module S M₂] → EquivLike (M ≃ₛₗ[σ] M₂) M M₂
@DFunLike.coe : {F : Sort u_1} →
  {α : outParam (Sort u_2)} → {β : outParam (α → Sort u_3)} → [self : DFunLike F α β] → F → (a : α) → β a
ENNReal : Type
ENNReal.instAddCommMonoidWithOne : AddCommMonoidWithOne ENNReal
@Eq : {α : Sort u_1} → α → α → Prop
@EquivLike.toFunLike : {E : Sort u_1} → {α : Sort u_2} → {β : Sort u_3} → [EquivLike E α β] → FunLike E α β
EuclideanSpace : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Exists : {α : Sort u_1} → (α → Prop) → Prop
Fin : ℕ → Type
Fin.fintype : (n : ℕ) → Fintype (Fin n)
Finite.of_fintype : ∀ (α : Type u_1) [Fintype α], Finite α
FiniteDimensional.finiteDimensional_pi' : ∀ (K : Type u_1) [inst : DivisionRing K] {ι : Type u_2} [Finite ι]
  (M : ι → Type u_3) [inst_2 : (i : ι) → AddCommGroup (M i)] [inst_3 : (i : ι) → Module K (M i)]
  [∀ (i : ι), FiniteDimensional K (M i)], FiniteDimensional K ((i : ι) → M i)
@FiniteDimensional.rclike_to_real : ∀ {K : Type u_1} [inst : RCLike K], FiniteDimensional ℝ K
@Function.hasSMul : {ι : Type u_1} → {M : Type u_2} → {α : Type u_3} → [SMul M α] → SMul M (ι → α)
@Glue : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (A → X) → (A → Y) → Type (max u_3 u_2)
@Glue.diagramHomeomorph : {A : Type u_1} →
  {O : Type u_2} →
    {C : Type u_3} →
      {A' : Type u_4} →
        {O' : Type u_5} →
          {C' : Type u_6} →
            [inst : TopologicalSpace O] →
              [inst_1 : TopologicalSpace C] →
                [inst_2 : TopologicalSpace O'] →
                  [inst_3 : TopologicalSpace C'] →
                    (e : A → O) →
                      (j : A → C) →
                        (e' : A' → O') →
                          (j' : A' → C') →
                            (bA : A ≃ A') →
                              (bO : O ≃ₜ O') →
                                (bC : C ≃ₜ C') →
                                  (∀ (a : A), bO (e a) = e' (bA a)) →
                                    (∀ (a : A), bC (j a) = j' (bA a)) → Glue e j ≃ₜ Glue e' j'
@Glue.inl : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (e : A → X) → (f : A → Y) → X → Glue e f
@Glue.inr : {A : Type u_1} → {X : Type u_2} → {Y : Type u_3} → (e : A → X) → (f : A → Y) → Y → Glue e f
@Glue.instTopologicalSpace : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      (e : A → X) → (f : A → Y) → [TopologicalSpace X] → [TopologicalSpace Y] → TopologicalSpace (Glue e f)
@Glue.lift : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      {Z : Type u_4} →
        {e : A → X} → {f : A → Y} → (g : X → Z) → (h : Y → Z) → (∀ (q : A), g (e q) = h (f q)) → Glue e f → Z
@HAdd.hAdd : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HAdd α β γ] → α → β → γ
@HSMul.hSMul : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HSMul α β γ] → α → β → γ
@HSub.hSub : {α : Type u_1} → {β : Type u_2} → {γ : outParam (Type u_3)} → [self : HSub α β γ] → α → β → γ
Homeomorph : (X : Type u_1) → (Y : Type u_2) → [TopologicalSpace X] → [TopologicalSpace Y] → Type (max u_1 u_2)
@Homeomorph.instEquivLike : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → EquivLike (X ≃ₜ Y) X Y
@Homeomorph.instGroup : {X : Type u_1} → [inst : TopologicalSpace X] → Group (X ≃ₜ X)
Homeomorph.refl : (X : Type u_1) → [inst : TopologicalSpace X] → X ≃ₜ X
@Homeomorph.symm : {X : Type u_1} →
  {Y : Type u_2} → [inst : TopologicalSpace X] → [inst_1 : TopologicalSpace Y] → X ≃ₜ Y → Y ≃ₜ X
@InnerProductSpace.toNormedSpace : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {inst : RCLike 𝕜} → {inst_1 : SeminormedAddCommGroup E} → [self : InnerProductSpace 𝕜 E] → NormedSpace 𝕜 E
ℤ : Type
Int.instAddCommGroup : AddCommGroup ℤ
Int.instAddCommMonoid : AddCommMonoid ℤ
Int.instAddGroup : AddGroup ℤ
Int.instCommRing : CommRing ℤ
Int.instRing : Ring ℤ
Int.instSemiring : Semiring ℤ
@IsOpen : {X : Type u_1} → [TopologicalSpace X] → Set X → Prop
@LT.lt : {α : Type u_1} → [self : LT α] → α → α → Prop
Lean.Name : Type
Lean.Name.anonymous : Lean.Name
Lean.Name.num : Lean.Name → ℕ → Lean.Name
Lean.Name.str : Lean.Name → String → Lean.Name
@LinearEquiv : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        (σ : R →+* S) →
          {σ' : S →+* R} →
            [RingHomInvPair σ σ'] →
              [RingHomInvPair σ' σ] →
                (M : Type u_3) →
                  (M₂ : Type u_4) →
                    [inst_4 : AddCommMonoid M] →
                      [inst_5 : AddCommMonoid M₂] → [Module R M] → [Module S M₂] → Type (max u_3 u_4)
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
@Matrix.vecCons : {α : Type u_1} → {n : ℕ} → α → (Fin n → α) → Fin n.succ → α
@Matrix.vecEmpty : {α : Type u_1} → Fin 0 → α
@Membership.mem : {α : outParam (Type u_1)} → {γ : Type u_2} → [self : Membership α γ] → γ → α → Prop
@Metric.ball : {α : Type u_1} → [PseudoMetricSpace α] → α → ℝ → Set α
@Monoid.Coprod.instGroup : {G : Type u_1} →
  {H : Type u_2} → [inst : Group G] → [inst_1 : Group H] → Group (Monoid.Coprod G H)
@MonoidHom.range : {G : Type u_1} → [inst : Group G] → {N : Type u_2} → [inst_1 : Group N] → (G →* N) → Subgroup N
@MulAction.instMulAction : {G : Type u_1} →
  {α : Type u_2} → [inst : Group G] → [MulAction G α] → (H : Subgroup G) → MulAction (↥H) α
MulAction.orbitRel : (G : Type u_1) → (α : Type u_2) → [inst : Group G] → [MulAction G α] → Setoid α
Multiplicative : Type u_1 → Type u_1
@Multiplicative.group : {α : Type u_1} → [AddGroup α] → Group (Multiplicative α)
ℕ : Type
Nat.succ : ℕ → ℕ
@Ne : {α : Sort u_1} → α → α → Prop
@NonUnitalCStarAlgebra.toNormedSpace : {A : Type u_1} → [self : NonUnitalCStarAlgebra A] → NormedSpace ℂ A
@NonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra : {A : Type u_1} →
  [self : NonUnitalCommCStarAlgebra A] → NonUnitalCStarAlgebra A
@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing : {α : Type u_1} →
  [self : NonUnitalSeminormedCommRing α] → NonUnitalSeminormedRing α
@NonUnitalSeminormedRing.toSeminormedAddCommGroup : {α : Type u_1} →
  [NonUnitalSeminormedRing α] → SeminormedAddCommGroup α
Nonempty : Sort u_1 → Prop
@norm : {E : Type u_1} → [self : Norm E] → E → ℝ
@NormedAddCommGroup.toAddCommGroup : {E : Type u_1} → [self : NormedAddCommGroup E] → AddCommGroup E
@NormedCommRing.toSeminormedCommRing : {α : Type u_1} → [β : NormedCommRing α] → SeminormedCommRing α
@NormedSpace.toModule : {𝕜 : Type u_1} →
  {E : Type u_2} → {inst : NormedField 𝕜} → {inst_1 : SeminormedAddCommGroup E} → [self : NormedSpace 𝕜 E] → Module 𝕜 E
Not : Prop → Prop
@OfNat.ofNat : {α : Type u_1} → (x : ℕ) → [self : OfNat α x] → α
@One.toOfNat1 : {α : Type u_1} → [One α] → OfNat α 1
@OnePoint.instTopologicalSpace : {X : Type u_1} → [TopologicalSpace X] → TopologicalSpace (OnePoint X)
@OnePoint.some : {X : Type u_1} → X → OnePoint X
Pi.Function.module : (I : Type u_1) →
  (α : Type u_2) → (β : Type u_3) → [inst : Semiring α] → [inst_1 : AddCommMonoid β] → [Module α β] → Module α (I → β)
@Pi.addCommGroup : {I : Type u_1} → {f : I → Type u_2} → [(i : I) → AddCommGroup (f i)] → AddCommGroup ((i : I) → f i)
@Pi.addCommMonoid : {I : Type u_1} →
  {f : I → Type u_2} → [(i : I) → AddCommMonoid (f i)] → AddCommMonoid ((i : I) → f i)
@Pi.instAdd : {ι : Type u_1} → {M : ι → Type u_2} → [(i : ι) → Add (M i)] → Add ((i : ι) → M i)
@Pi.instSub : {ι : Type u_1} → {G : ι → Type u_2} → [(i : ι) → Sub (G i)] → Sub ((i : ι) → G i)
@Pi.instZero : {ι : Type u_1} → {M : ι → Type u_2} → [(i : ι) → Zero (M i)] → Zero ((i : ι) → M i)
@Pi.normedAddCommGroup : {ι : Type u_1} →
  {G : ι → Type u_2} → [Fintype ι] → [(i : ι) → NormedAddCommGroup (G i)] → NormedAddCommGroup ((i : ι) → G i)
@Pi.normedSpace : {𝕜 : Type u_1} →
  [inst : NormedField 𝕜] →
    {ι : Type u_2} →
      {E : ι → Type u_3} →
        [inst_1 : Fintype ι] →
          [inst_2 : (i : ι) → SeminormedAddCommGroup (E i)] →
            [(i : ι) → NormedSpace 𝕜 (E i)] → NormedSpace 𝕜 ((i : ι) → E i)
@Pi.topologicalSpace : {ι : Type u_2} →
  {Y : ι → Type u_1} → [t₂ : (i : ι) → TopologicalSpace (Y i)] → TopologicalSpace ((i : ι) → Y i)
PiLp.innerProductSpace._proof_1 : (1 + 1).AtLeastTwo
Suppliers.lean:265:8: warning: `PiLp.innerProductSpace._proof_1` refers to an auto-generated auxiliary declaration. These are not stable across refactors; consider using a different approach.

Note: This linter can be disabled with `set_option linter.auxLemma false`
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
Prod : Type u_1 → Type u_2 → Type (max u_1 u_2)
@Prod.fst : {α : Type u_1} → {β : Type u_2} → α × β → α
@Prod.mk : {α : Type u_1} → {β : Type u_2} → α → β → α × β
@Prod.snd : {α : Type u_1} → {β : Type u_2} → α × β → β
@PseudoMetricSpace.toUniformSpace : {α : Type u_1} → [self : PseudoMetricSpace α] → UniformSpace α
@QuotientAddGroup.instTopologicalSpace : {G : Type u_1} →
  [TopologicalSpace G] → [inst : AddGroup G] → (N : AddSubgroup G) → TopologicalSpace (G ⧸ N)
@RCLike.toInnerProductSpaceReal : {𝕜 : Type u_1} → [inst : RCLike 𝕜] → InnerProductSpace ℝ 𝕜
ℝ : Type
@Real.exp_lt_exp : ∀ {x y : ℝ}, Real.exp x < Real.exp y ↔ x < y
Real.instAdd : Add ℝ
Real.instAddCommGroup : AddCommGroup ℝ
Real.instAddCommMonoid : AddCommMonoid ℝ
Real.instDivisionRing : DivisionRing ℝ
Real.instLT : LT ℝ
Real.instMul : Mul ℝ
Real.instOne : One ℝ
Real.instPreorder : Preorder ℝ
Real.instRCLike : RCLike ℝ
Real.instSub : Sub ℝ
Real.instZero : Zero ℝ
Real.log_exp : ∀ (x : ℝ), Real.log (Real.exp x) = x
Real.normedAddCommGroup : NormedAddCommGroup ℝ
Real.normedCommRing : NormedCommRing ℝ
Real.normedField : NormedField ℝ
Real.pi_ne_zero : Real.pi ≠ 0
Real.pi_pos : 0 < Real.pi
Real.pseudoMetricSpace : PseudoMetricSpace ℝ
Real.semiring : Semiring ℝ
@Ring.toAddGroupWithOne : {R : Type u_1} → [self : Ring R] → AddGroupWithOne R
RingHom.id : (α : Type u_1) → [inst : NonAssocSemiring α] → α →+* α
@RingHomInvPair.ids : ∀ {R₁ : Type u_1} [inst : Semiring R₁], RingHomInvPair (RingHom.id R₁) (RingHom.id R₁)
@RingHomSurjective.ids : ∀ {R₁ : Type u_1} [inst : Semiring R₁], RingHomSurjective (RingHom.id R₁)
SecondCountableTopology : (α : Type u_1) → [t : TopologicalSpace α] → Prop
@SeminormedCommRing.toNonUnitalSeminormedCommRing : {α : Type u_1} →
  [β : SeminormedCommRing α] → NonUnitalSeminormedCommRing α
@SeminormedCommRing.toSeminormedRing : {α : Type u_1} → [self : SeminormedCommRing α] → SeminormedRing α
@SeminormedRing.toPseudoMetricSpace : {α : Type u_1} → [self : SeminormedRing α] → PseudoMetricSpace α
@Semiring.toModule : {R : Type u_1} → [inst : Semiring R] → Module R R
@Semiring.toNonAssocSemiring : {α : Type u_1} → [self : Semiring α] → NonAssocSemiring α
Set : Type u_1 → Type u_1
@Set.Elem : {α : Type u_1} → Set α → Type u_1
@Set.Icc : {α : Type u_1} → [Preorder α] → α → α → Set α
@Set.Ioo : {α : Type u_1} → [Preorder α] → α → α → Set α
@Set.image : {α : Type u_1} → {β : Type u_2} → (α → β) → Set α → Set β
@Set.instMembership : {α : Type u_1} → Membership α (Set α)
@Set.ofPred : {α : Type u_1} → (α → Prop) → Set α
@SetLike.instMembership : {A : Type u_1} → {B : Type u_2} → [i : SetLike A B] → Membership B A
Subgroup : (G : Type u_1) → [Group G] → Type u_1
@Subgroup.instSetLike : {G : Type u_1} → [inst : Group G] → SetLike (Subgroup G) G
@Subgroup.toGroup : {G : Type u_1} → [inst : Group G] → (H : Subgroup G) → Group ↥H
Submodule : (R : Type u_1) → (M : Type u_2) → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [Module R M] → Type u_2
@Submodule.Quotient.addCommGroup : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Ring R] → [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → (p : Submodule R M) → AddCommGroup (M ⧸ p)
@Submodule.Quotient.addCommMonoid : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Ring R] → [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → (p : Submodule R M) → AddCommMonoid (M ⧸ p)
@Submodule.addCommGroup : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Ring R] → [inst_1 : AddCommGroup M] → {module_M : Module R M} → (p : Submodule R M) → AddCommGroup ↥p
@Submodule.addCommMonoid : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Semiring R] → [inst_1 : AddCommMonoid M] → {module_M : Module R M} → (p : Submodule R M) → AddCommMonoid ↥p
@Submodule.setLike : {R : Type u_1} →
  {M : Type u_2} → [inst : Semiring R] → [inst_1 : AddCommMonoid M] → [inst_2 : Module R M] → SetLike (Submodule R M) M
@Submodule.zero : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Semiring R] → [inst_1 : AddCommMonoid M] → {module_M : Module R M} → (p : Submodule R M) → Zero ↥p
@Subtype : {α : Sort u_1} → (α → Prop) → Sort (max 1 u_1)
@Subtype.mk : {α : Sort u_1} → {p : α → Prop} → (val : α) → p val → Subtype p
@Subtype.val : {α : Sort u_1} → {p : α → Prop} → Subtype p → α
T2Space : (X : Type u_1) → [TopologicalSpace X] → Prop
TopologicalSpace : Type u_1 → Type u_1
TopologicalSpace.Opens : (α : Type u_1) → [TopologicalSpace α] → Type u_1
@TopologicalSpace.Opens.instSetLike : {α : Type u_1} →
  [inst : TopologicalSpace α] → SetLike (TopologicalSpace.Opens α) α
@TopologicalSpace.Opens.mk : {α : Type u_1} →
  [inst : TopologicalSpace α] → (carrier : Set α) → IsOpen carrier → TopologicalSpace.Opens α
@UniformSpace.toTopologicalSpace : {α : Type u_1} → [self : UniformSpace α] → TopologicalSpace α
UpperHalfPlane : Type
UpperHalfPlane.instTopologicalSpace : TopologicalSpace UpperHalfPlane
ZMod : ℕ → Type
ZMod.commRing : (n : ℕ) → CommRing (ZMod n)
@Zero.toOfNat0 : {α : Type u_1} → [Zero α] → OfNat α 0
fact_one_le_two_ennreal : Fact (1 ≤ 2)
@id : {α : Sort u_1} → α → α
@inferInstance : {α : Sort u_1} → [i : α] → α
instCommCStarAlgebraComplex : CommCStarAlgebra ℂ
@instHAdd : {α : Type u_1} → [Add α] → HAdd α α α
@instHSMul : {α : Type u_1} → {β : Type u_2} → [SMul α β] → HSMul α β β
@instHSub : {α : Type u_1} → [Sub α] → HSub α α α
@instNonUnitalCStarAlgebraForall : {ι : Type u_1} →
  {A : ι → Type u_2} → [Fintype ι] → [(i : ι) → NonUnitalCStarAlgebra (A i)] → NonUnitalCStarAlgebra ((i : ι) → A i)
@instOfNat : {n : ℕ} → OfNat ℤ n
@instOfNatAtLeastTwo : {R : Type u_1} → {n : ℕ} → [NatCast R] → [n.AtLeastTwo] → OfNat R n
instOfNatNat : (n : ℕ) → OfNat ℕ n
@instSMulOfMul : {α : Type u_1} → [Mul α] → SMul α α
@instTopologicalSpaceProd : {X : Type u_1} →
  {Y : Type u_2} → [t₁ : TopologicalSpace X] → [t₂ : TopologicalSpace Y] → TopologicalSpace (X × Y)
@instTopologicalSpaceQuotient : {X : Type u_1} →
  {s : Setoid X} → [t : TopologicalSpace X] → TopologicalSpace (Quotient s)
@instTopologicalSpaceSubtype : {X : Type u_1} → {p : X → Prop} → [t : TopologicalSpace X] → TopologicalSpace (Subtype p)
@NormalCrossingDeformation.relative_field : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M]
  [inst_1 : ChartedSpace (NormalCrossingDeformation.Model n) M]
  [inst_2 : IsManifold (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)) (↑⊤) M] [T2Space M]
  [SecondCountableTopology M] (D : NormalCrossingDeformation.Family n M) (r₀ r₁ : ℝ),
  0 < r₀ →
    r₀ < r₁ →
      ∀ (Omega : Set ℂ),
        IsOpen Omega →
          0 ∉ Omega →
            {q | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} ⊆ Omega →
              ∀ (W : (x : M) → TangentSpace (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)) x),
                ContMDiffOn (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n))
                    (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)).tangent (↑⊤) (fun x => ⟨x, W x⟩)
                    (D.height ⁻¹' Omega) →
                  (∀ (x : M), D.height x ∈ Omega → (mfderiv% D.parameter x) (W x) = 1) →
                    (∀ (x : M), D.height x ∈ Omega → (mfderiv% D.height x) (W x) = 0) →
                      ∃ V,
                        (ContMDiff (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n))
                            (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)).tangent ↑⊤ fun x => ⟨x, V x⟩) ∧
                          (∀ (x : M), (mfderiv% D.parameter x) (V x) = 1) ∧
                            (∀ (x : M), (mfderiv% D.height x) (V x) = 0) ∧
                              NormalCrossingDeformation.TangentToBranches D V ∧
                                ∃ U,
                                  IsOpen U ∧
                                    {q | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} ⊆ U ∧ U ⊆ Omega ∧ ∀ (x : M), D.height x ∈ U → V x = W x
@NormalCrossingDeformation.endpoint_transport : ∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M]
  [inst_1 : ChartedSpace (NormalCrossingDeformation.Model n) M]
  [inst_2 : IsManifold (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)) (↑⊤) M] [T2Space M]
  [SecondCountableTopology M] (D : NormalCrossingDeformation.Family n M) (J : Set ℝ),
  IsOpen J →
    Set.Icc 0 1 ⊆ J →
      Set.range D.parameter ⊆ J →
        ∀ (rho : ℝ),
          0 < rho →
            (∀ (x : M), ‖D.height x‖ < rho) →
              (∀ (K : Set ℂ),
                  IsCompact K → K ⊆ Metric.ball 0 rho → IsCompact {x | D.parameter x ∈ Set.Icc 0 1 ∧ D.height x ∈ K}) →
                ∀ (V : (x : M) → TangentSpace (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)) x),
                  (ContMDiff (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n))
                      (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)).tangent ↑⊤ fun x => ⟨x, V x⟩) →
                    (∀ (x : M), (mfderiv% D.parameter x) (V x) = 1) →
                      (∀ (x : M), (mfderiv% D.height x) (V x) = 0) →
                        NormalCrossingDeformation.TangentToBranches D V →
                          ∀ (W : (x : M) → TangentSpace (modelWithCornersSelf ℝ (NormalCrossingDeformation.Model n)) x)
                            (A : Set ℂ),
                            (∀ (x : M), D.height x ∈ A → V x = W x) →
                              ∃ F,
                                (∀ (x : NormalCrossingDeformation.Fibre D 0), D.height ↑(F x) = D.height ↑x) ∧
                                  ∀ (x : NormalCrossingDeformation.Fibre D 0),
                                    ∃ g,
                                      g 0 = ↑x ∧
                                        g 1 = ↑(F x) ∧
                                          IsMIntegralCurveOn g V (Set.Icc 0 1) ∧
                                            (∀ t ∈ Set.Icc 0 1, D.parameter (g t) = t ∧ D.height (g t) = D.height ↑x) ∧
                                              (D.height ↑x ∈ A → IsMIntegralCurveOn g W (Set.Icc 0 1)) ∧
                                                ∀ (y : M),
                                                  ∀ i ∈ D.coordinates y,
                                                    ∀ a ∈ Set.Icc 0 1,
                                                      ∀ b ∈ Set.Icc 0 1,
                                                        Set.MapsTo g (Set.uIcc a b) (D.charts y).source →
                                                          ((↑(D.charts y).toPartialEquiv (g a)).1 i = 0 ↔
                                                            (↑(D.charts y).toPartialEquiv (g b)).1 i = 0)
```
