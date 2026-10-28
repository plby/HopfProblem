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
