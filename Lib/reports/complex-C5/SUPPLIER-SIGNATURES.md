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
