# K10 Stage 6 — `#check` of every reused supplier, per boundary

The reused-supplier lists are those of ledger §3 for each boundary. Each list was checked with a
scratch file importing the boundary's destination modules; the output below is the verbatim
`#check` output (no errors).

## B01 reused suppliers (34 names, all resolve at the working head)

```text
@AffineCyclicAction.coprime_charge_no_fixed_point : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (L : Submodule ℤ E) (M : E ≃L[ℝ] E) (A : ↥L ≃ₗ[ℤ] ↥L),
  (∀ (l : ↥L), ↑(A l) = M ↑l) →
    ∀ (m : ℕ),
      0 < m →
        M ^ m = 1 →
          ∀ (v : ↥L),
            M ↑v = ↑v →
              ∀ (gamma : E →L[ℝ] ℝ),
                (∀ (x : E), gamma (M x) = gamma x) →
                  ∀ (chi : ↥L →+ ℤ),
                    (∀ (l : ↥L), gamma ↑l = ↑(chi l)) →
                      (chi v).gcd ↑m = 1 → ∀ (j : ℕ), 0 < j → j < m → ∀ (x : E), (M ^ j) x + (↑j / ↑m) • ↑v - x ∉ L
@CoveringQuotient.chartedSpace : {E : Type u_1} →
  {M : Type u_2} →
    {Q : Type u_3} →
      {G : Type u_4} →
        [inst : NormedAddCommGroup E] →
          [inst_1 : TopologicalSpace M] →
            [ChartedSpace E M] →
              [inst_3 : TopologicalSpace Q] →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] → {q : M → Q} → IsQuotientCoveringMap q G → ChartedSpace E Q
@CoveringQuotient.contMDiff_project : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} {M : Type u_3}
  {Q : Type u_4} {G : Type u_5} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] [inst_3 : TopologicalSpace M]
  [inst_4 : ChartedSpace E M] [inst_5 : TopologicalSpace Q] [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (n : WithTop ℕ∞) [IsManifold (modelWithCornersSelf 𝕜 E) n M],
  (∀ (g : G), ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n fun x => g • x) →
    ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n q
@CoveringQuotient.isManifold : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} {M : Type u_3}
  {Q : Type u_4} {G : Type u_5} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] [inst_3 : TopologicalSpace M]
  [inst_4 : ChartedSpace E M] [inst_5 : TopologicalSpace Q] [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (n : WithTop ℕ∞) [IsManifold (modelWithCornersSelf 𝕜 E) n M],
  (∀ (g : G), ContMDiff (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n fun x => g • x) →
    IsManifold (modelWithCornersSelf 𝕜 E) n Q
EquivariantQuotientGeometry.homotopy_shrink : ∀ (G : Type u_1) [inst : Group G] {U : Type u_2}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [inst_3 : ContinuousConstSMul G U] {F : Type u_3}
  [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [inst_6 : ContinuousConstSMul G F] {W : Type u_2}
  [inst_7 : TopologicalSpace W] [inst_8 : MulAction G W] [inst_9 : ContinuousConstSMul G W] (e : C(W, U))
  (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (r : C(↑unitInterval × U, U))
  (heq : ∀ (g : G) (t : ↑unitInterval) (u : U), r (t, g • u) = g • r (t, u)) (rW : C(↑unitInterval × W, W))
  (heqW : ∀ (g : G) (t : ↑unitInterval) (w : W), rW (t, g • w) = g • rW (t, w)),
  (∀ (t : ↑unitInterval) (w : W), r (t, e w) = e (rW (t, w))) →
    ∀ (t : ↑unitInterval) (q : MulAction.orbitRel.Quotient G (W × F)),
      (EquivariantQuotientGeometry.quotientHomotopy G r heq)
          (t, (EquivariantQuotientGeometry.quotientInclusion G e he) q) =
        (EquivariantQuotientGeometry.quotientInclusion G e he)
          ((EquivariantQuotientGeometry.quotientHomotopy G rW heqW) (t, q))
EquivariantQuotientGeometry.inclusion_shrink : ∀ (G : Type u_1) [inst : Group G] {U : Type u_2}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [ContinuousConstSMul G U] {F : Type u_3}
  [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [ContinuousConstSMul G F] {W : Type u_2}
  [inst_7 : TopologicalSpace W] [inst_8 : MulAction G W] [ContinuousConstSMul G W] (e : C(W, U))
  (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (pW : W) (hpW : ∀ (g : G), g • pW = pW) (p : U)
  (hp : ∀ (g : G), g • p = p),
  e pW = p →
    (EquivariantQuotientGeometry.quotientInclusion G e he).comp (EquivariantQuotientGeometry.inclusion G pW hpW) =
      EquivariantQuotientGeometry.inclusion G p hp
EquivariantQuotientGeometry.quotientInclusion : (G : Type u_1) →
  [inst : Group G] →
    {U : Type u_2} →
      [inst_1 : TopologicalSpace U] →
        [inst_2 : MulAction G U] →
          {F : Type u_3} →
            [inst_3 : TopologicalSpace F] →
              [inst_4 : MulAction G F] →
                {W : Type u_2} →
                  [inst_5 : TopologicalSpace W] →
                    [inst_6 : MulAction G W] →
                      (e : C(W, U)) →
                        (∀ (g : G) (w : W), e (g • w) = g • e w) →
                          C(MulAction.orbitRel.Quotient G (W × F), MulAction.orbitRel.Quotient G (U × F))
EquivariantQuotientGeometry.retraction_shrink : ∀ (G : Type u_1) [inst : Group G] {U : Type u_2}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [ContinuousConstSMul G U] {F : Type u_3}
  [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [ContinuousConstSMul G F] {W : Type u_2}
  [inst_7 : TopologicalSpace W] [inst_8 : MulAction G W] [ContinuousConstSMul G W] (e : C(W, U))
  (he : ∀ (g : G) (w : W), e (g • w) = g • e w),
  (EquivariantQuotientGeometry.retraction G).comp (EquivariantQuotientGeometry.quotientInclusion G e he) =
    EquivariantQuotientGeometry.retraction G
EquivariantQuotientGeometry.slice_shrink : ∀ (G : Type u_1) [inst : Group G] {U : Type u_2}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [ContinuousConstSMul G U] {F : Type u_3}
  [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [ContinuousConstSMul G F] {W : Type u_2}
  [inst_7 : TopologicalSpace W] [inst_8 : MulAction G W] [ContinuousConstSMul G W] (e : C(W, U))
  (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (z : W),
  (EquivariantQuotientGeometry.quotientInclusion G e he).comp (EquivariantQuotientGeometry.slice G z) =
    EquivariantQuotientGeometry.slice G (e z)
@FreeProductDiagonal.free_proper_diagonal : ∀ {ι : Type u_1} {H : ι → Type u_2} [inst : (i : ι) → Group (H i)]
  {B X : Type u_3} [inst_1 : TopologicalSpace B] [inst_2 : TopologicalSpace X] [T2Space B] [LocallyCompactSpace B]
  [T2Space X] [inst_6 : MulAction (Monoid.CoprodI H) B] [inst_7 : MulAction (Monoid.CoprodI H) X]
  [ContinuousConstSMul (Monoid.CoprodI H) B] [ContinuousConstSMul (Monoid.CoprodI H) X]
  [ProperlyDiscontinuousSMul (Monoid.CoprodI H) B] (p : X → B),
  Continuous p →
    (∀ (g : Monoid.CoprodI H) (x : X), p (g • x) = g • p x) →
      (∀ (i : ι) (h : H i) (x : X), Monoid.CoprodI.of h • x = x → h = 1) →
        IsCancelSMul (Monoid.CoprodI H) X ∧ ProperlyDiscontinuousSMul (Monoid.CoprodI H) X
@FreeProductDiagonal.quotient_cover : ∀ {ι : Type u_1} {H : ι → Type u_2} [inst : (i : ι) → Group (H i)]
  {B X : Type u_3} [inst_1 : TopologicalSpace B] [inst_2 : TopologicalSpace X] [T2Space B] [LocallyCompactSpace B]
  [T2Space X] [inst_6 : MulAction (Monoid.CoprodI H) B] [inst_7 : MulAction (Monoid.CoprodI H) X]
  [ContinuousConstSMul (Monoid.CoprodI H) B] [ContinuousConstSMul (Monoid.CoprodI H) X]
  [ProperlyDiscontinuousSMul (Monoid.CoprodI H) B] (p : X → B),
  Continuous p →
    (∀ (g : Monoid.CoprodI H) (x : X), p (g • x) = g • p x) →
      (∀ (i : ι) (h : H i) (x : X), Monoid.CoprodI.of h • x = x → h = 1) →
        IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Monoid.CoprodI H) X)) (Monoid.CoprodI H)
@MarkedLatticeExtension.AffineDataIso : {K L : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [Module.Free ℤ K] →
        [Module.Finite ℤ K] →
          [Module.Free ℤ L] →
            [Module.Finite ℤ L] →
              MarkedLatticeExtension.FiniteAffineData K → MarkedLatticeExtension.FiniteAffineData L → Type u_1
@MarkedLatticeExtension.Deck : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] → [Module.Finite ℤ K] → MarkedLatticeExtension.FiniteAffineData K → Type u_1
MarkedLatticeExtension.FiniteAffineData : (K : Type u_1) → [AddCommGroup K] → Type u_1
@MarkedLatticeExtension.affineTorusAction : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          MarkedLatticeExtension.CyclicFreeProduct D.order →* Equiv.Perm (MarkedLatticeExtension.LatticeTorus K)
@MarkedLatticeExtension.deckExtension_maps : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K),
  (MarkedLatticeExtension.deckExtension D).inl = MarkedLatticeExtension.translation D ∧
    (MarkedLatticeExtension.deckExtension D).rightHom = MarkedLatticeExtension.deckProjection D
@MarkedLatticeExtension.deckMap : {K L : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [inst_2 : Module.Free ℤ K] →
        [inst_3 : Module.Finite ℤ K] →
          [inst_4 : Module.Free ℤ L] →
            [inst_5 : Module.Finite ℤ L] →
              {D : MarkedLatticeExtension.FiniteAffineData K} →
                {D' : MarkedLatticeExtension.FiniteAffineData L} →
                  MarkedLatticeExtension.AffineDataIso D D' →
                    MarkedLatticeExtension.Deck D ≃* MarkedLatticeExtension.Deck D'
@MarkedLatticeExtension.deckMap_coherence : ∀ {K L : Type u_1} [inst : AddCommGroup K] [inst_1 : AddCommGroup L]
  [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L] [inst_5 : Module.Finite ℤ L]
  {K' : Type u_1} [inst_6 : AddCommGroup K'] [inst_7 : Module.Free ℤ K'] [inst_8 : Module.Finite ℤ K']
  {D : MarkedLatticeExtension.FiniteAffineData K} {D' : MarkedLatticeExtension.FiniteAffineData L}
  {D'' : MarkedLatticeExtension.FiniteAffineData K'} (f : MarkedLatticeExtension.AffineDataIso D D')
  (g : MarkedLatticeExtension.AffineDataIso D' D''),
  MarkedLatticeExtension.deckMap (f.trans g) =
      (MarkedLatticeExtension.deckMap f).trans (MarkedLatticeExtension.deckMap g) ∧
    MarkedLatticeExtension.deckMap (MarkedLatticeExtension.AffineDataIso.refl D) =
      MulEquiv.refl (MarkedLatticeExtension.Deck D)
@MarkedLatticeExtension.deckPresentation : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          PresentedGroup (MarkedLatticeExtension.deckRelators D) ≃* MarkedLatticeExtension.Deck D
@MarkedLatticeExtension.deckRealization_faithful : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) {H : Type u_1} [Nonempty H]
  (rho : MarkedLatticeExtension.CyclicFreeProduct D.order →* Equiv.Perm H),
  Function.Injective ⇑rho → Function.Injective ⇑(MarkedLatticeExtension.deckRealization D rho)
@MarkedLatticeExtension.deckRealization_range : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) {H : Type u_1}
  (rho : MarkedLatticeExtension.CyclicFreeProduct D.order →* Equiv.Perm H),
  (MarkedLatticeExtension.deckRealization D rho).range =
    Subgroup.closure
      ((Set.range fun k =>
          (MarkedLatticeExtension.deckRealization D rho)
            ((MarkedLatticeExtension.translation D) (Multiplicative.ofAdd k))) ∪
        Set.range fun i => (MarkedLatticeExtension.deckRealization D rho) (MarkedLatticeExtension.finiteLift D i))
@MarkedLatticeExtension.equivariantOrbitHomeomorph : {J J' X X' : Type u_1} →
  [inst : Group J] →
    [inst_1 : Group J'] →
      [inst_2 : TopologicalSpace X] →
        [inst_3 : TopologicalSpace X'] →
          (rho : J →* Equiv.Perm X) →
            (rho' : J' →* Equiv.Perm X') →
              (f : J ≃* J') →
                (h : X ≃ₜ X') →
                  (∀ (g : J) (x : X), h ((rho g) x) = (rho' (f g)) (h x)) →
                    Quotient (MarkedLatticeExtension.orbitRelation rho) ≃ₜ
                      Quotient (MarkedLatticeExtension.orbitRelation rho')
@MarkedLatticeExtension.finiteDeckPresentation : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          {d : ℕ} →
            (b : Module.Basis (Fin d) ℤ K) →
              PresentedGroup ↑(MarkedLatticeExtension.finiteDeckRelators D b) ≃* MarkedLatticeExtension.Deck D
@MarkedLatticeExtension.finite_affine_iterate : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) (i : Fin 2) (j : ℕ)
  (x : MarkedLatticeExtension.RealSpace K),
  ((MarkedLatticeExtension.affineTorusAction D) (MarkedLatticeExtension.cyclicGenerator D.order i) ^ j)
        (MarkedLatticeExtension.torusMk x) =
      MarkedLatticeExtension.torusMk
        ((MarkedLatticeExtension.realEquiv (D.linear i ^ j).toAddEquiv) x +
          ↑j • MarkedLatticeExtension.affineShift D i) ∧
    (MarkedLatticeExtension.affineTorusAction D) (MarkedLatticeExtension.cyclicGenerator D.order i) ^ D.order i = 1
@OrbitComparison.relationHomeomorph : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        (r : Setoid X) → (s : Setoid Y) → (b : X ≃ₜ Y) → (∀ (x y : X), r x y ↔ s (b x) (b y)) → Quotient r ≃ₜ Quotient s
@OrbitComparison.relationHomeomorph_mk : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (r : Setoid X) (s : Setoid Y) (b : X ≃ₜ Y) (hb : ∀ (x y : X), r x y ↔ s (b x) (b y))
  (x : X), (OrbitComparison.relationHomeomorph r s b hb) ⟦x⟧ = ⟦b x⟧
@OrbitComparison.relationHomeomorph_smooth : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] {E : Type u_3} {F : Type u_4} [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E]
  [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] {H : Type u_5} {J : Type u_6} [inst_6 : TopologicalSpace H]
  [inst_7 : TopologicalSpace J] (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ F J) [inst_8 : ChartedSpace H X]
  [inst_9 : ChartedSpace J Y] (r : Setoid X) (s : Setoid Y) [inst_10 : ChartedSpace H (Quotient r)]
  [inst_11 : ChartedSpace J (Quotient s)] (b : X ≃ₜ Y) (hb : ∀ (x y : X), r x y ↔ s (b x) (b y)),
  IsLocalDiffeomorph I I (↑⊤) (Quotient.mk r) →
    IsLocalDiffeomorph I' I' (↑⊤) (Quotient.mk s) →
      ContMDiff I I' ↑⊤ ⇑b →
        ContMDiff I' I ↑⊤ ⇑b.symm →
          ContMDiff I I' ↑⊤ ⇑(OrbitComparison.relationHomeomorph r s b hb) ∧
            ContMDiff I' I ↑⊤ ⇑(OrbitComparison.relationHomeomorph r s b hb).symm
StabilizerNeighborhood.Neighborhood : (G : Type u_1) →
  (B : Type u_2) → [inst : Group G] → [TopologicalSpace B] → [MulAction G B] → B → Type u_2
StabilizerNeighborhood.chart : (G : Type u_1) →
  (B : Type u_2) →
    [inst : Group G] →
      [inst_1 : TopologicalSpace B] →
        [inst_2 : MulAction G B] →
          [inst_3 : ContinuousConstSMul G B] →
            (p : B) →
              (U : StabilizerNeighborhood.Neighborhood G B p) →
                (F : Type u_3) →
                  [inst_4 : TopologicalSpace F] →
                    [inst_5 : MulAction G F] →
                      [ContinuousConstSMul G F] →
                        DiagonalQuotient.Space (↥(MulAction.stabilizer G p)) (↥U.domain) F ≃ₜ
                          ↑(DiagonalQuotient.projection G B F ⁻¹' ↑(StabilizerNeighborhood.baseImage G B p U))
StabilizerNeighborhood.chart_mk : ∀ (G : Type u_1) (B : Type u_2) [inst : Group G] [inst_1 : TopologicalSpace B]
  [inst_2 : MulAction G B] [inst_3 : ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p)
  (F : Type u_3) [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [inst_6 : ContinuousConstSMul G F]
  (x : ↥U.domain) (y : F),
  ↑((StabilizerNeighborhood.chart G B p U F)
        (DiagonalQuotient.quotient (↥(MulAction.stabilizer G p)) (↥U.domain) F (x, y))) =
    DiagonalQuotient.quotient G B F (↑x, y)
StabilizerNeighborhood.chart_projection : ∀ (G : Type u_1) (B : Type u_2) [inst : Group G] [inst_1 : TopologicalSpace B]
  [inst_2 : MulAction G B] [inst_3 : ContinuousConstSMul G B] (p : B) (U : StabilizerNeighborhood.Neighborhood G B p)
  (F : Type u_3) [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [inst_6 : ContinuousConstSMul G F]
  (x : ↥U.domain) (y : F),
  DiagonalQuotient.projection G B F
      ↑((StabilizerNeighborhood.chart G B p U F)
          (DiagonalQuotient.quotient (↥(MulAction.stabilizer G p)) (↥U.domain) F (x, y))) =
    DiagonalQuotient.baseQuotient G B ↑x
StabilizerNeighborhood.fibreHomeomorph : (G : Type u_1) →
  (B : Type u_2) →
    [inst : Group G] →
      [inst_1 : TopologicalSpace B] →
        [inst_2 : MulAction G B] →
          [ContinuousConstSMul G B] →
            (p : B) →
              (F : Type u_3) →
                [inst_4 : TopologicalSpace F] →
                  [inst_5 : MulAction G F] →
                    [ContinuousConstSMul G F] →
                      StabilizerNeighborhood.Neighborhood G B p →
                        MulAction.orbitRel.Quotient (↥(MulAction.stabilizer G p)) F ≃ₜ
                          ↑(DiagonalQuotient.projection G B F ⁻¹' {DiagonalQuotient.baseQuotient G B p})
StabilizerNeighborhood.fibreHomeomorph_mk : ∀ (G : Type u_1) (B : Type u_2) [inst : Group G]
  [inst_1 : TopologicalSpace B] [inst_2 : MulAction G B] [inst_3 : ContinuousConstSMul G B] (p : B) (F : Type u_3)
  [inst_4 : TopologicalSpace F] [inst_5 : MulAction G F] [inst_6 : ContinuousConstSMul G F]
  (U : StabilizerNeighborhood.Neighborhood G B p) (y : F),
  ↑((StabilizerNeighborhood.fibreHomeomorph G B p F U) ⟦y⟧) = DiagonalQuotient.quotient G B F (p, y)
StabilizerNeighborhood.preciselyInvariant_exists : ∀ (G : Type u_1) (B : Type u_2) [inst : Group G]
  [inst_1 : TopologicalSpace B] [inst_2 : MulAction G B] [ContinuousConstSMul G B] (p : B) [T2Space B]
  [LocallyCompactSpace B] [ProperlyDiscontinuousSMul G B] (O : TopologicalSpace.Opens B),
  p ∈ O → ∃ U, p ∈ U ∧ U ≤ O ∧ ∀ g ∉ MulAction.stabilizer G p, Disjoint ((fun x => g • x) '' ↑U) ↑U
```

## B02 reused suppliers (21 names, all resolve at the working head)

```text
ComplexGeometry.CuspFilling.PeriodicFan : ℕ → Type u_1 → Type u_1
@ComplexGeometry.CuspFilling.exists_maximalChartPoint : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (x : ComplexGeometry.ToricFanSpace P.fan),
  ∃ i,
    ∃ (hi : ComplexGeometry.CuspFilling.IsMaximalCone P i),
      ∃ z, ComplexGeometry.toricChartMap P.fan i (ComplexGeometry.CuspFilling.maximalChartPoint P hi z) = x
@ComplexGeometry.CuspFilling.filling_exists : ∀ {g : ℕ} {ι : Type u_1} [Countable ι]
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ε : ℝ),
  0 < ε →
    ∃ ρ, ∃ (hρ : ρ ≤ C.radius), 0 < ρ ∧ ρ < C.radius ∧ Nonempty (ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε)
@ComplexGeometry.CuspFilling.toricHeight_maximalChartPoint : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) {i : ι} (hi : ComplexGeometry.CuspFilling.IsMaximalCone P i)
  (z : Fin (g + 1) → ℂ),
  ComplexGeometry.toricHeight P.fan ⋯
      (ComplexGeometry.toricChartMap P.fan i (ComplexGeometry.CuspFilling.maximalChartPoint P hi z)) =
    ∏ k, z k
ComplexGeometry.HolomorphicUnitCocycle : ℕ → ℝ → Type
@ComplexGeometry.TranslationLift : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) → (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → ComplexGeometry.TranslationSection Λ M hM → Type u_1
@ComplexGeometry.TranslationSection : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → Type u_1
@ComplexGeometry.correctedToricAction : {r : ℕ} →
  {ι : Type u_1} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (B : Matrix (Fin r) (Fin r) ℤ) →
          ComplexGeometry.ShearInvariantFan fan B →
            (ρ : ℝ) →
              ComplexGeometry.HolomorphicUnitCocycle r ρ →
                (Fin r → ℤ) → ComplexGeometry.ToricTube fan hfan ρ ≃ₜ ComplexGeometry.ToricTube fan hfan ρ
@ComplexGeometry.toricFan_hausdorff_secondCountable : ∀ {n : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan n ι)
  [Countable ι],
  T2Space (ComplexGeometry.ToricFanSpace fan) ∧ SecondCountableTopology (ComplexGeometry.ToricFanSpace fan)
@ComplexGeometry.toricHeight_chart : ∀ {r : ℕ} {ι : Type u_1} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (i : ι) (p : (fan.cone i).characterPoint),
  ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p) =
    p (Multiplicative.ofAdd ⟨ComplexGeometry.heightCharacter r, ⋯⟩)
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
@ComplexGeometry.translationClass_isotopy_iff : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ]
  [inst_4 : IsZLattice ℝ Λ] (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ)
  (σ τ : ComplexGeometry.TranslationSection Λ M hM),
  ComplexGeometry.translationClass Λ M hM σ = ComplexGeometry.translationClass Λ M hM τ ↔
    ComplexGeometry.TranslationIsotopy Λ M hM σ τ
@ComplexGeometry.translationClass_surjective : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [inst_4 : IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ), Function.Surjective (ComplexGeometry.translationClass Λ M hM)
@ComplexGeometry.translationDefect_change_lift : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM)
  (s t : ComplexGeometry.TranslationLift Λ M hM σ),
  ∃ l,
    (∀ (θ : ℝ), t.value θ = s.value θ + ↑l) ∧
      ComplexGeometry.translationDefect Λ M hM σ t =
        ComplexGeometry.translationDefect Λ M hM σ s + (ComplexGeometry.latticeDifference Λ M hM) l
@MappingTorus.LatticeModel.Data.defect_isotopy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section), D.Isotopic f g → D.defect f = D.defect g
@MappingTorus.LatticeModel.Data.defect_surjective_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (d : ↥D.lattice),
  ∃ f, ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧ D.defect f = D.image.mkQ d
@MappingTorus.LatticeModel.Data.defect_zero_smooth_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    (D.defect f = 0 ↔
      ∃ b, ContDiff ℝ (↑⊤) b ∧ (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s))
@MappingTorus.LatticeModel.Data.polynomial : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E ≃L[ℝ] E) → E → ℝ → E
@MappingTorus.LatticeModel.Data.polynomial_natural : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  (D : MappingTorus.LatticeModel.Data E) (D' : MappingTorus.LatticeModel.Data E') (L : D.Intertwiner D') (v : E)
  (s : ℝ),
  L.realMap (MappingTorus.LatticeModel.Data.polynomial D.monodromy v s) =
    MappingTorus.LatticeModel.Data.polynomial D'.monodromy (L.realMap v) s
@MappingTorus.LatticeModel.Data.polynomial_recurrence : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E),
      MappingTorus.LatticeModel.Data.polynomial M v 0 = 0 ∧
        MappingTorus.LatticeModel.Data.polynomial M v 1 = v ∧
          ∀ (s : ℝ),
            MappingTorus.LatticeModel.Data.polynomial M v (s + 1) =
              M (MappingTorus.LatticeModel.Data.polynomial M v s) + v
@MappingTorus.LatticeModel.Data.polynomial_untwist : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∃ k,
      (∀ (s : ℝ), k s = MappingTorus.LatticeModel.Data.polynomial D.monodromy c s) ∧
        ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
          ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
            ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm ∧
              ∀ (z : D.Total c), (D.base 0) ((D.untwist c k hk) z) = (D.base c) z
```

## B03 reused suppliers (9 names, all resolve at the working head)

```text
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
@Glue.diagramHomeomorph_composition : ∀ {A : Type u_1} {O : Type u_2} {C : Type u_3} {A' : Type u_4} {O' : Type u_5}
  {C' : Type u_6} [inst : TopologicalSpace O] [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace O']
  [inst_3 : TopologicalSpace C'] {A'' : Type u_7} {O'' : Type u_8} {C'' : Type u_9} [inst_4 : TopologicalSpace O'']
  [inst_5 : TopologicalSpace C''] (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C') (e'' : A'' → O'')
  (j'' : A'' → C'') (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C') (cA : A' ≃ A'') (cO : O' ≃ₜ O'') (cC : C' ≃ₜ C'')
  (he : ∀ (a : A), bO (e a) = e' (bA a)) (hj : ∀ (a : A), bC (j a) = j' (bA a))
  (he' : ∀ (a : A'), cO (e' a) = e'' (cA a)) (hj' : ∀ (a : A'), cC (j' a) = j'' (cA a))
  (he'' : ∀ (a : A), cO (bO (e a)) = e'' (cA (bA a))) (hj'' : ∀ (a : A), cC (bC (j a)) = j'' (cA (bA a))),
  (Glue.diagramHomeomorph e j e' j' bA bO bC he hj).trans (Glue.diagramHomeomorph e' j' e'' j'' cA cO cC he' hj') =
    Glue.diagramHomeomorph e j e'' j'' (bA.trans cA) (bO.trans cO) (bC.trans cC) he'' hj''
@Glue.diagramHomeomorph_identity : ∀ {A : Type u_1} {O : Type u_2} {C : Type u_3} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] (e : A → O) (j : A → C),
  Glue.diagramHomeomorph e j e j (Equiv.refl A) (Homeomorph.refl O) (Homeomorph.refl C) ⋯ ⋯ = Homeomorph.refl (Glue e j)
@Glue.diagramHomeomorph_inl : ∀ {A : Type u_1} {O : Type u_2} {C : Type u_3} {A' : Type u_4} {O' : Type u_5}
  {C' : Type u_6} [inst : TopologicalSpace O] [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace O']
  [inst_3 : TopologicalSpace C'] (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C') (bA : A ≃ A') (bO : O ≃ₜ O')
  (bC : C ≃ₜ C') (he : ∀ (a : A), bO (e a) = e' (bA a)) (hj : ∀ (a : A), bC (j a) = j' (bA a)) (x : O),
  (Glue.diagramHomeomorph e j e' j' bA bO bC he hj) (Glue.inl e j x) = Glue.inl e' j' (bO x)
@Glue.diagramHomeomorph_inr : ∀ {A : Type u_1} {O : Type u_2} {C : Type u_3} {A' : Type u_4} {O' : Type u_5}
  {C' : Type u_6} [inst : TopologicalSpace O] [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace O']
  [inst_3 : TopologicalSpace C'] (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C') (bA : A ≃ A') (bO : O ≃ₜ O')
  (bC : C ≃ₜ C') (he : ∀ (a : A), bO (e a) = e' (bA a)) (hj : ∀ (a : A), bC (j a) = j' (bA a)) (x : C),
  (Glue.diagramHomeomorph e j e' j' bA bO bC he hj) (Glue.inr e j x) = Glue.inr e' j' (bC x)
@Glue.diagramHomeomorph_unique : ∀ {A : Type u_1} {O : Type u_2} {C : Type u_3} {A' : Type u_4} {O' : Type u_5}
  {C' : Type u_6} [inst : TopologicalSpace O] [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace O']
  [inst_3 : TopologicalSpace C'] (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C') (bA : A ≃ A') (bO : O ≃ₜ O')
  (bC : C ≃ₜ C') (he : ∀ (a : A), bO (e a) = e' (bA a)) (hj : ∀ (a : A), bC (j a) = j' (bA a))
  (f : Glue e j → Glue e' j'),
  (∀ (x : O), f (Glue.inl e j x) = Glue.inl e' j' (bO x)) →
    (∀ (x : C), f (Glue.inr e j x) = Glue.inr e' j' (bC x)) → f = ⇑(Glue.diagramHomeomorph e j e' j' bA bO bC he hj)
@Glue.gluingCharts : {H : Type u_1} →
  {B : Type u_2} →
    {O : Type u_3} →
      {C : Type u_4} →
        [inst : TopologicalSpace H] →
          [inst_1 : TopologicalSpace B] →
            [inst_2 : TopologicalSpace O] →
              [inst_3 : TopologicalSpace C] →
                [ChartedSpace H O] →
                  [ChartedSpace H C] →
                    (f : B → O) →
                      (i : B → C) → Topology.IsOpenEmbedding f → Topology.IsOpenEmbedding i → ChartedSpace H (Glue f i)
@Glue.isManifold : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace A]
  [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace Y] [inst_3 : Nonempty A] [inst_4 : Nonempty X]
  [inst_5 : Nonempty Y] {e : A → X} {f : A → Y} (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f)
  {𝕜 : Type u_4} [inst_6 : NontriviallyNormedField 𝕜] {E : Type u_5} [inst_7 : NormedAddCommGroup E]
  [inst_8 : NormedSpace 𝕜 E] [inst_9 : ChartedSpace E X] [inst_10 : ChartedSpace E Y] (n : WithTop ℕ∞)
  [IsManifold (modelWithCornersSelf 𝕜 E) n X] [IsManifold (modelWithCornersSelf 𝕜 E) n Y],
  ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (Glue.transitionLR he f) (Set.range e) →
    ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (Glue.transitionRL hf e) (Set.range f) →
      IsManifold (modelWithCornersSelf 𝕜 E) n (Glue e f)
```

## B04 reused suppliers (22 names, all resolve at the working head)

```text
Center.Native.Algebra.NoetherComplement.cusp_framing_coordinates : ∀ (ell : ℤ),
  (Center.Native.Algebra.nativeReconstruction Center.Native.eγ Center.Native.γ_eγ).totalEquiv (0, ell) =
    ell • Center.Native.eγ
Center.Native.Algebra.NoetherComplement.cusp_shift_values : Center.Native.paperData.cuspShift =
    (1 / 12) • ![-1, 1, -1, 4] ∧
  (Center.Native.M₀ℝ - 1).mulVec Center.Native.paperData.cuspShift = (1 / 12) • ![0, 0, 1, 1]
Center.Native.Algebra.NoetherComplement.finite_norms : ∑ j ∈ Finset.range 3,
      (Center.Native.Algebra.nativeExtension.R Center.Native.a₁ ^ j)
        (Center.Native.Algebra.NoetherComplement.presentation.eta Center.Native.a₁) =
    0 ∧
  ∑ j ∈ Finset.range 4,
        (Center.Native.Algebra.nativeExtension.R Center.Native.a₂ ^ j)
          (Center.Native.Algebra.NoetherComplement.presentation.eta Center.Native.a₂) =
      0 ∧
    ∀ (i : Fin 2),
      (Center.Native.Algebra.nativeExtension.R (![Center.Native.a₁, Center.Native.a₂] i))
              (Center.Native.Algebra.NoetherComplement.presentation.mark i) -
            Center.Native.Algebra.NoetherComplement.presentation.mark i +
          Center.Native.Algebra.NoetherComplement.presentation.charge i •
            Center.Native.Algebra.NoetherComplement.presentation.eta (![Center.Native.a₁, Center.Native.a₂] i) =
        0
Center.Native.Algebra.NoetherComplement.geometric_charge : ∀ (ell : ℤ),
  Center.Native.deckCharacter (Center.Native.meridianRelator ell) = Multiplicative.ofAdd (Center.Native.p ell) ∧
    Center.Native.p ell = 12 * ell - 1 ∧
      Center.Native.p ell = 12 * ell - 4 * Center.Native.ℓ₁ - 3 * Center.Native.ℓ₂ ∧
        (Center.Native.R ell).det = -Center.Native.p ell
Center.Native.Algebra.NoetherComplement.marked_coordinates : ↑(Center.Native.Algebra.NoetherComplement.presentation.eta
        Center.Native.a₁) =
    ![0, 6, -6, -2] ∧
  ↑(Center.Native.Algebra.NoetherComplement.presentation.eta Center.Native.a₂) = ![0, 0, -6, 3] ∧
    ↑(Center.Native.Algebra.NoetherComplement.presentation.eta Center.Native.a₀) = -Center.Native.eδ ∧
      Center.Native.Algebra.NoetherComplement.presentation.charge = ![1, -1] ∧
        ↑(Center.Native.Algebra.NoetherComplement.presentation.mark 0) = ![0, 2, -4, 0] ∧
          ↑(Center.Native.Algebra.NoetherComplement.presentation.mark 1) = ![0, -3, 3, 0]
Center.Native.Algebra.NoetherComplement.reconstructed_zero_smooth : ∀ (s : Center.Native.Λ)
  (hs : Center.Native.γ s = 1),
  ContMDiff (modelWithCornersSelf ℝ Center.Native.ModelSpace) (modelWithCornersSelf ℝ Center.Native.ModelSpace) ↑⊤
      ⇑(Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs 0) ∧
    ContMDiff (modelWithCornersSelf ℝ Center.Native.ModelSpace) (modelWithCornersSelf ℝ Center.Native.ModelSpace) ↑⊤
      ⇑(Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs 0).symm
Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph : (s : Center.Native.Λ) →
  (hs : Center.Native.γ s = 1) →
    (ell : ℤ) → Center.Native.Algebra.NoetherComplement.Reconstructed s hs ell ≃ₜ Center.Native.ToricClosed ell
Center.Native.Algebra.NoetherComplement.reconstruction_values : ∀ (s : Center.Native.Λ) (hs : Center.Native.γ s = 1)
  (ell : ℤ),
  (∀ (x : Center.Native.Algebra.NoetherComplement.SplitOpen s hs),
      (Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs ell)
          (Glue.inl (Center.Native.Algebra.NoetherComplement.splitEnd s hs)
            (Center.Native.Algebra.NoetherComplement.splitCollar s hs ∘
              ⇑(Center.Native.Algebra.NoetherComplement.splitShear s hs ell).symm)
            x) =
        Center.Native.toricCuspCap.inclusion ell ((Center.Native.Algebra.nativeSplitOrbitHomeomorph s hs) x)) ∧
    (∀ (x : Center.Native.ToricCap.Cap),
        (Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs ell)
            (Glue.inr (Center.Native.Algebra.NoetherComplement.splitEnd s hs)
              (Center.Native.Algebra.NoetherComplement.splitCollar s hs ∘
                ⇑(Center.Native.Algebra.NoetherComplement.splitShear s hs ell).symm)
              x) =
          Center.Native.toricCuspCap.capInclusion ell x) ∧
      ∀ (x : Center.Native.Algebra.NoetherComplement.Reconstructed s hs ell),
        Center.Native.toricProjection ell
            ((Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs ell) x) =
          Center.Native.Algebra.NoetherComplement.reconstructedProjection s hs ell x
Center.Native.Algebra.NoetherComplement.signed_unit_framing : Center.Native.ℓ₁ = 1 ∧
  Center.Native.ℓ₂ = -1 ∧
    Center.Native.p 0 = -1 ∧
      ∀ (ell : ℤ),
        ((Center.Native.p ell).natAbs = 1 ↔ ell = 0) ∧ (ell = 0 ↔ Center.Native.p ell = -1) ∧ Center.Native.p ell ≠ 1
Center.Native.Algebra.NoetherComplement.splittingComparison : (s t : Center.Native.Λ) →
  (hs : Center.Native.γ s = 1) →
    (ht : Center.Native.γ t = 1) →
      (ell : ℤ) →
        Center.Native.Algebra.NoetherComplement.Reconstructed s hs ell ≃ₜ
          Center.Native.Algebra.NoetherComplement.Reconstructed t ht ell
Center.Native.Algebra.NoetherComplement.splittingComparison_comp : ∀ (s t u : Center.Native.Λ)
  (hs : Center.Native.γ s = 1) (ht : Center.Native.γ t = 1) (hu : Center.Native.γ u = 1) (ell : ℤ),
  (Center.Native.Algebra.NoetherComplement.splittingComparison s t hs ht ell).trans
      (Center.Native.Algebra.NoetherComplement.splittingComparison t u ht hu ell) =
    Center.Native.Algebra.NoetherComplement.splittingComparison s u hs hu ell
Center.Native.Algebra.NoetherComplement.splittingComparison_identity : ∀ (s : Center.Native.Λ)
  (hs : Center.Native.γ s = 1) (ell : ℤ),
  Center.Native.Algebra.NoetherComplement.splittingComparison s s hs hs ell =
    Homeomorph.refl (Center.Native.Algebra.NoetherComplement.Reconstructed s hs ell)
Center.Native.Algebra.nativeAffineData : MarkedLatticeExtension.FiniteAffineData Center.Native.Λ
Center.Native.Algebra.nativeAffineData_values : Center.Native.Algebra.nativeAffineData.order = ![3, 4] ∧
  Center.Native.Algebra.nativeAffineData.linear =
      ![Center.Native.Algebra.nativeAction Center.Native.a₁, Center.Native.Algebra.nativeAction Center.Native.a₂] ∧
    Center.Native.Algebra.nativeAffineData.vector = ![Center.Native.v₁, Center.Native.v₂]
Center.Native.Algebra.nativeBasePerm : MarkedLatticeExtension.CyclicFreeProduct
    Center.Native.Algebra.nativeAffineData.order →*
  Equiv.Perm UpperHalfPlane
Center.Native.Complex.CuspFilling.nativeFanHomeomorph_dense : ∀
  (P : ComplexGeometry.CuspFilling.PeriodicFan 2 Center.Native.Complex.NativeFanIndex)
  (hP : P.fan = Center.Native.Complex.nativeSmoothFan) (ρ : ℝ) (t : ↥(ComplexGeometry.ToricOpen 2 ρ)),
  Center.Native.Complex.CuspFilling.nativeFanHomeomorph (cast ⋯ ↑(ComplexGeometry.CuspFilling.denseTorusPoint P ρ t)) =
    Center.Native.ToricCap.torusMk ![(↑t).1 0, (↑t).1 1, (↑t).2]
Center.Native.ToricClosed : ℤ → Type
Center.Native.baseCuspEnd : (R : ℝ) → 0 < R → Center.Native.Circle₁ × ↑Center.Native.Collar → Center.Native.BaseOrbifold
Center.Native.baseMk : UpperHalfPlane → Center.Native.BaseOrbifold
Center.Native.horoPoint : (R : ℝ) → 0 < R → ℝ → ↑Center.Native.Collar → UpperHalfPlane
Center.Native.toricProjection : (ℓ : ℤ) → Center.Native.ToricClosed ℓ → Center.Native.CompactBase
Center.Native.toricSmoothZero : Center.Native.ToricCap.toricCuspDataHalf.toCuspCapData.SmoothZero
```

## B05 reused suppliers (20 names, all resolve at the working head)

```text
@AnalyticOnNhd.eq_of_eventuallyEq : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] {F : Type u_3} [inst_3 : NormedAddCommGroup F]
  [inst_4 : NormedSpace 𝕜 F] {f g : E → F} [PreconnectedSpace E],
  AnalyticOnNhd 𝕜 f Set.univ → AnalyticOnNhd 𝕜 g Set.univ → ∀ {z₀ : E}, f =ᶠ[nhds z₀] g → f = g
Center.Native.Complex.Finite.finite_frames_compatible : ∀ (P Q : Center.Native.Complex.PeriodInput),
  (∀ (z : UpperHalfPlane), P.periods.plane z = Q.periods.plane z) →
    ∀ (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i),
      ComplexGeometry.Hol (Center.Native.Complex.Finite.finiteNeighborhoodAtlas P i r).charts
          (Center.Native.Complex.Finite.finiteNeighborhoodAtlas Q i r).charts id ∧
        ComplexGeometry.Hol (Center.Native.Complex.Finite.finiteNeighborhoodAtlas Q i r).charts
          (Center.Native.Complex.Finite.finiteNeighborhoodAtlas P i r).charts id
Center.Native.Complex.Finite.finite_local_conclusion : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c)
  (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i),
  ComplexGeometry.Hol
      (Center.Native.Complex.Finite.finiteNeighborhoodAtlas (Center.Native.Complex.constructedPeriodInput c hc) i
          r).charts
      (Center.Native.Complex.Finite.finiteBaseAtlas i r).charts (Center.Native.Complex.Finite.finiteProjection i r) ∧
    IsLocalDiffeomorph (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3)))
        (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 (Center.Native.Complex.Finite.finiteToOpen i r) ∧
      ComplexGeometry.Smooth
          (Center.Native.Complex.Finite.finiteNeighborhoodAtlas (Center.Native.Complex.constructedPeriodInput c hc) i
              r).charts
          (Center.Native.Complex.Finite.nativeNeighborhoodSmoothCharts i r) id ∧
        ComplexGeometry.Smooth (Center.Native.Complex.Finite.nativeNeighborhoodSmoothCharts i r)
          (Center.Native.Complex.Finite.finiteNeighborhoodAtlas (Center.Native.Complex.constructedPeriodInput c hc) i
              r).charts
          id
Center.Native.Complex.Finite.finite_projection_equation : ∀ (P : Center.Native.Complex.PeriodInput) (i : Fin 2)
  (r : Center.Native.FinitePoint.Charts.Radius i) (z : ↥(Center.Native.FinitePoint.Charts.disc i r))
  (x : Center.Native.Torus 4),
  ↑((Center.Native.Complex.Finite.coarseDiscCoordinate i r)
        (Center.Native.Complex.Finite.finiteProjection i r
          ((Center.Native.FinitePoint.Charts.chart 0 i r) (Center.Native.FinitePoint.Charts.sourceMk i r (z, x))))) =
    ↑((Center.Native.Complex.Finite.nativeDiscCoordinate i r) z) ^ Center.Native.FinitePoint.order i
Center.Native.Complex.Finite.finite_shrink_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput) (i : Fin 2)
  (r s : Center.Native.FinitePoint.Charts.Radius i) (hs : ↑s ≤ ↑r),
  ComplexGeometry.Hol (Center.Native.Complex.Finite.finiteNeighborhoodAtlas P i s).charts
    (Center.Native.Complex.Finite.finiteNeighborhoodAtlas P i r).charts
    ⇑(Center.Native.FinitePoint.Charts.shrink 0 i r s hs)
Center.Native.Complex.gamma_holomorphic : ∀ (g : Center.Native.Γ),
  ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts Center.Native.Complex.baseAtlas.charts fun z => g • z
Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.periodTotalAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) (Center.Native.Total 4)
@ComplexGeometry.HolomorphicPeriodFamily : {B : Type u_1} →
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
                      (F : Type u_5) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max u_1 u_4)
@ComplexGeometry.affineTorusAction_holomorphic : ∀ {B : Type u_2} [inst : TopologicalSpace B] {E : Type u_3}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_4}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_5}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_6}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u_1} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V} [T2Space B]
  [SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (D : ComplexGeometry.AffineTorusData P Λ)
  (g : G),
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p => g • p
@ComplexGeometry.affine_contMDiffAt : ∀ {B : Type u_4} [inst : TopologicalSpace B] {E : Type u_5}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_6}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_7}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_8}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u_1}
  [inst_9 : TopologicalSpace B'] {E' : Type u_2} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type u_3} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type u_7} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type u_8} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A → ∀ (t : B → V') (U : Set B), IsOpen U → (∀ (Q' : ⋯), ⋯) → ∀ (p : B × V), ⋯
@ComplexGeometry.period_choice_independent : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (P P' : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (b : B), P.plane b = P'.plane b) →
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts id ∧
      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P').charts (ComplexGeometry.vectorAtlas P).charts id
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
@ComplexGeometry.vectorAtlas_real_compatible : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.realProductCharts a) id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.vectorAtlas P).charts id
@ComplexGeometry.vector_projection : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst
@ComplexGeometry.vector_sections_fibres : ∀ {B : Type u_1} [inst : TopologicalSpace B] {E : Type u_2}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type u_3}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type u_4}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (x : V), ComplexGeometry.Hol a.charts (ComplexGeometry.vectorAtlas P).charts fun b => (b, x)) ∧
    ∀ (b : B),
      ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.vectorAtlas P).charts fun x => (b, x)
@ComplexManifold.base_coordinate_power : ∀ {M : Type u_1} [inst : TopologicalSpace M] [T2Space M] {n : ℕ} {Q : Type u_2}
  [TopologicalSpace Q] (q : M → Q) (F : Q → ℂ) (π : M → ℂ) (m : ℕ),
  (∀ (x : M), F (q x) = π x ^ m) →
    ∀ (φ : OpenPartialHomeomorph M (Fin n → ℂ)) (j : Fin n),
      (∀ x ∈ φ.source, π x = ↑φ x j) → ∀ z ∈ φ.target, F (q (↑φ.symm z)) = z j ^ m
@ComplexManifold.cyclic_base_descent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : T2Space M] [inst_4 : ChartedSpace E M]
  [IsManifold (modelWithCornersSelf ℂ E) 1 M] (m : ℕ) [inst_6 : NeZero m]
  [inst_7 : MulAction (Multiplicative (ZMod m)) M] [inst_8 : ContinuousConstSMul (Multiplicative (ZMod m)) M]
  (hfree : ∀ (g : Multiplicative (ZMod m)) (x : M), g • x = x → g = 1),
  (∀ (g : Multiplicative (ZMod m)), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (π : M → ℂ),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ) 1 π →
        ∀ (ζ : ℂ),
          IsPrimitiveRoot ζ m →
            (∀ (x : M), π (Multiplicative.ofAdd 1 • x) = ζ * π x) →
              have hq := ⋯;
              ∃! F, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ ℂ) 1 F ∧ ∀ (x : M), F ⟦x⟧ = π x ^ m
@ComplexManifold.cyclic_holomorphic_quotient : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  (m : ℕ) [inst_5 : NeZero m] [inst_6 : T2Space M] [SecondCountableTopology M]
  [inst_8 : MulAction (Multiplicative (ZMod m)) M] [inst_9 : ContinuousConstSMul (Multiplicative (ZMod m)) M]
  (hfree : ∀ (g : Multiplicative (ZMod m)) (x : M), g • x = x → g = 1),
  (∀ (g : Multiplicative (ZMod m)), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    have hq := ⋯;
    IsManifold (modelWithCornersSelf ℂ E) 1 (MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) M) ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1
          (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m)) M)) ∧
        ∀ (y : MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) M), Nat.card { x // ⟦x⟧ = y } = m
@ComplexManifold.finite_holomorphic_quotient : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u_2} [inst_2 : TopologicalSpace M] [inst_3 : T2Space M] [SecondCountableTopology M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {G : Type u_3} [inst_7 : Group G]
  [inst_8 : Finite G] [inst_9 : MulAction G M] [inst_10 : ContinuousConstSMul G M]
  (hfree : ∀ (g : G) (x : M), g • x = x → g = 1),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    have hq := ⋯;
    IsManifold (modelWithCornersSelf ℂ E) 1 (MulAction.orbitRel.Quotient G M) ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1
          (Quotient.mk (MulAction.orbitRel G M)) ∧
        T2Space (MulAction.orbitRel.Quotient G M) ∧
          SecondCountableTopology (MulAction.orbitRel.Quotient G M) ∧
            ∀ (y : MulAction.orbitRel.Quotient G M), Nat.card { x // ⟦x⟧ = y } = Nat.card G
```

## B06 reused suppliers (22 names, all resolve at the working head)

```text
Center.Native.Complex.CuspFilling.NativeAttachment : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
@Center.Native.Complex.CuspFilling.NativeCompletion : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.CuspFilling.NativeAttachment c hc → Type
@Center.Native.Complex.CuspFilling.completionProjection : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    (A : Center.Native.Complex.CuspFilling.NativeAttachment c hc) →
      Center.Native.Complex.CuspFilling.NativeCompletion A → Center.Native.CompactBase
Center.Native.Complex.CuspFilling.nativeEndOpen_exists_rep : ∀ (δ : ℝ),
  0 < δ →
    ∀ (y : ↥(Center.Native.Complex.CuspFilling.nativeEndOpen δ)),
      ∃ z x, 1 / δ < (Center.Native.Complex.cuspParameter z).im ∧ Center.Native.openCenterMk (z, x) = ↑y
Center.Native.Complex.CuspFilling.nativeEndOpen_mk_mem : ∀ (δ : ℝ),
  0 < δ →
    δ < 1 →
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4),
        1 / δ < (Center.Native.Complex.cuspParameter z).im →
          Center.Native.openCenterMk (z, x) ∈ Center.Native.Complex.CuspFilling.nativeEndOpen δ
@ComplexGeometry.CuspFilling.BlockSignReindex.actions_neg : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (a : ℝ) (m : Fin g → ℤ) (x : ComplexGeometry.ToricTube P.fan ⋯ ρ),
  (ComplexGeometry.correctedToricAction (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P).fan ⋯
        (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P).block
        (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P).shears ρ
        (ComplexGeometry.CuspFilling.correctionUnits
          (ComplexGeometry.CuspFilling.scaledCorrection (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C)
            a)
          ρ hρ)
        m)
      x =
    (ComplexGeometry.correctedToricAction P.fan ⋯ P.block P.shears ρ
        (ComplexGeometry.CuspFilling.correctionUnits (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ) (-m))
      x
@ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : ρ ≤ C.radius) →
            (a : ℝ) →
              ComplexGeometry.CuspFilling.Filled (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
                  (ComplexGeometry.CuspFilling.scaledCorrection
                    (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) a)
                  ρ hρ ≃ₜ
                ComplexGeometry.CuspFilling.Filled P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
@ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock_bihol : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (ε : ℝ) (A : ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε)
  (A' :
    ComplexGeometry.CuspFilling.FillingData (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
      (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) ρ hρ ε)
  (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1 + ε)),
  ComplexGeometry.Bihol (A'.atlas a ha).charts (A.atlas a ha).charts
    (ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock P C ρ hρ a)
@ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock_height : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (a : ℝ)
  (x :
    ComplexGeometry.CuspFilling.Filled (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
      (ComplexGeometry.CuspFilling.scaledCorrection (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) a) ρ
      hρ),
  ComplexGeometry.CuspFilling.filledHeight P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
      ((ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock P C ρ hρ a) x) =
    ComplexGeometry.CuspFilling.filledHeight (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
      (ComplexGeometry.CuspFilling.scaledCorrection (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) a) ρ
      hρ x
@ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock_mk : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (a : ℝ) (x : ComplexGeometry.ToricTube P.fan ⋯ ρ),
  (ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock P C ρ hρ a)
      (ComplexGeometry.CuspFilling.filledMk (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
        (ComplexGeometry.CuspFilling.scaledCorrection (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) a)
        ρ hρ x) =
    ComplexGeometry.CuspFilling.filledMk P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ x
@ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock_realPeriod : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (a : ℝ) (ζ : ℂ) (hζ : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ζ)‖ < ρ) (n m : Fin g → ℝ),
  (ComplexGeometry.CuspFilling.BlockSignReindex.filledNegBlock P C ρ hρ a)
      (ComplexGeometry.CuspFilling.realPeriodPoint (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P)
        (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) ρ hρ a ζ hζ n m) =
    ComplexGeometry.CuspFilling.realPeriodPoint P C ρ hρ a ζ hζ n (-m)
@ComplexGeometry.CuspFilling.BlockSignReindex.orbitRel_neg : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ)
  (hρ : ρ ≤ C.radius) (a : ℝ) (x y : ComplexGeometry.ToricTube P.fan ⋯ ρ),
  (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
        (ComplexGeometry.ToricTube (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P).fan ⋯ ρ))
      x y ↔
    (MulAction.orbitRel (Multiplicative (Fin g → ℤ)) (ComplexGeometry.ToricTube P.fan ⋯ ρ)) x y
@ComplexGeometry.CuspFilling.BlockSignReindex.periodMatrix_neg : ∀ {g : ℕ} {ι : Type u_1}
  (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) (C : ComplexGeometry.CuspFilling.Correction g) (a : ℝ) (ζ : ℂ),
  ComplexGeometry.CuspFilling.periodMatrix (ComplexGeometry.CuspFilling.BlockSignReindex.negBlock P).block
      (ComplexGeometry.CuspFilling.BlockSignReindex.negCorrection C) a ζ =
    -ComplexGeometry.CuspFilling.periodMatrix P.block C a ζ
@ComplexGeometry.CuspFilling.Filled : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → ρ ≤ C.radius → Type u_1
@ComplexGeometry.CuspFilling.FillingData : {g : ℕ} →
  {ι : Type u_1} →
    ComplexGeometry.CuspFilling.PeriodicFan g ι →
      (C : ComplexGeometry.CuspFilling.Correction g) → (ρ : ℝ) → ρ ≤ C.radius → ℝ → Type u_1
@ComplexGeometry.CuspFilling.filledHeight : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) → (hρ : ρ ≤ C.radius) → ComplexGeometry.CuspFilling.Filled P C ρ hρ → ↑(Metric.ball 0 ρ)
@ComplexGeometry.CuspFilling.filledMk : {g : ℕ} →
  {ι : Type u_1} →
    (P : ComplexGeometry.CuspFilling.PeriodicFan g ι) →
      (C : ComplexGeometry.CuspFilling.Correction g) →
        (ρ : ℝ) →
          (hρ : ρ ≤ C.radius) → ComplexGeometry.ToricTube P.fan ⋯ ρ → ComplexGeometry.CuspFilling.Filled P C ρ hρ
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
@ComplexGeometry.affineCuspGauge_peripheral : ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_1} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (Y : ℝ) (P : ℂ → E →L[ℂ] F),
      DifferentiableOn ℂ P ↑(ComplexGeometry.logStripOpen Y) →
        (∀ s ∈ ComplexGeometry.logStripOpen Y, ∀ (x : E), (P (s + 1)) (x + N x) = (P s) x) →
          have A := fun s => (P s) (ComplexGeometry.affineCuspPolynomial N d s);
          ∃ (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
            (∀ (s : ↥(ComplexGeometry.LogStrip Y)) (v : F),
                (ComplexGeometry.logarithmicTranslation Y A hA) (⟨↑s + 1, ⋯⟩, v + (P (↑s + 1)) d) =
                  (⟨↑s + 1, ⋯⟩, v - A ↑s)) ∧
              ComplexGeometry.Bihol (ComplexGeometry.gaugeOrbitAtlas Y A hA).charts
                (ComplexGeometry.gaugeOrbitAtlas Y (fun x => 0) ⋯).charts
                (ComplexGeometry.logarithmicTranslationQuotient Y A hA)
@ComplexGeometry.affineCuspGauge_shift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type u_2} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (P : ℂ → E →L[ℂ] F),
      (∀ (s : ℂ) (x : E), (P (s + 1)) (x + N x) = (P s) x) →
        ∀ (s : ℂ) (x : E),
          (P (s + 1)) (x + N x + d) - (P (s + 1)) (ComplexGeometry.affineCuspPolynomial N d (s + 1)) =
            (P s) x - (P s) (ComplexGeometry.affineCuspPolynomial N d s)
@ComplexGeometry.affineCuspPolynomial : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → (E →L[ℂ] E) → E → ℂ → E
@ComplexGeometry.logarithmicTranslationQuotient_biholomorphic : ∀ {F : Type u_1} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
  ComplexGeometry.Bihol (ComplexGeometry.gaugeOrbitAtlas Y A hA).charts
    (ComplexGeometry.gaugeOrbitAtlas Y (fun x => 0) ⋯).charts (ComplexGeometry.logarithmicTranslationQuotient Y A hA)
```

## B07 reused suppliers (7 names, all resolve at the working head)

```text
@Center.Native.Complex.C5CorrectedFilling.PunctureCompatible : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} → Center.Native.Complex.C5CorrectedFilling c hc → Prop
Center.Native.Complex.CuspFilling.NativeFilledComparison : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
Center.Native.Complex.CuspFilling.nativeFilling_punctured : ∀ (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c)
  (r : ℝ) (hr : 0 < r) (hrD : r ≤ (Center.Native.Complex.nativeCuspPeriodData c hc).radius) (ρ : ℝ)
  (hρ : ρ ≤ (Center.Native.Complex.CuspFilling.nativeCorrection c hc r hr hrD).radius) (hρ0 : 0 < ρ) (hρr : ρ < r)
  (ε : ℝ)
  (A :
    ComplexGeometry.CuspFilling.FillingData Center.Native.Complex.CuspFilling.nativePeriodicFan
      (Center.Native.Complex.CuspFilling.nativeCorrection c hc r hr hrD) ρ hρ ε)
  (ha : 1 ∈ Set.Icc (-ε) (1 + ε)) (t : ↥(ComplexGeometry.ToricOpen 2 ρ))
  (ht :
    ↑(ComplexGeometry.CuspFilling.filledHeight Center.Native.Complex.CuspFilling.nativePeriodicFan
          (ComplexGeometry.CuspFilling.scaledCorrection
            (Center.Native.Complex.CuspFilling.nativeCorrection c hc r hr hrD) 1)
          ρ hρ
          (ComplexGeometry.CuspFilling.filledMk Center.Native.Complex.CuspFilling.nativePeriodicFan
            (ComplexGeometry.CuspFilling.scaledCorrection
              (Center.Native.Complex.CuspFilling.nativeCorrection c hc r hr hrD) 1)
            ρ hρ
            (ComplexGeometry.CuspFilling.denseTorusPoint Center.Native.Complex.CuspFilling.nativePeriodicFan ρ t))) ≠
      0),
  ↑((Center.Native.Complex.CuspFilling.nativeFilling c hc r hr hrD ρ hρ hρ0 hρr ε A ha).punctured
        ⟨ComplexGeometry.CuspFilling.filledMk Center.Native.Complex.CuspFilling.nativePeriodicFan
            (ComplexGeometry.CuspFilling.scaledCorrection
              (Center.Native.Complex.CuspFilling.nativeCorrection c hc r hr hrD) 1)
            ρ hρ (ComplexGeometry.CuspFilling.denseTorusPoint Center.Native.Complex.CuspFilling.nativePeriodicFan ρ t),
          ht⟩) =
    ComplexGeometry.cuspToricMk (Center.Native.Complex.nativeCuspPeriodData c hc) ⟨↑t, ⋯⟩
Center.Native.Complex.CuspFilling.nativeZeroFilled : ∀ (C : ComplexGeometry.CuspFilling.Correction 2) (ρ : ℝ)
  (hρ : ρ ≤ C.radius),
  ρ ≤ 1 →
    ∀ (ε : ℝ) (A : ComplexGeometry.CuspFilling.FillingData Center.Native.Complex.CuspFilling.nativePeriodicFan C ρ hρ ε)
      (ha : 0 ∈ Set.Icc (-ε) (1 + ε)),
      ∃ Z,
        (∀
            (x :
              ComplexGeometry.CuspFilling.Filled Center.Native.Complex.CuspFilling.nativePeriodicFan
                (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ),
            Center.Native.ToricCap.capHeight ↑(Z x) =
              ↑(ComplexGeometry.CuspFilling.filledHeight Center.Native.Complex.CuspFilling.nativePeriodicFan
                  (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ x)) ∧
          ComplexGeometry.Bihol (A.atlas 0 ha).charts (Center.Native.Complex.CuspFilling.naturalFilledAtlas ρ).charts
              Z ∧
            ∀
              (x :
                ComplexGeometry.ToricTube Center.Native.Complex.nativeSmoothFan Center.Native.Complex.nativeFanHeightOne
                  ρ)
              (hx : ‖Center.Native.ToricCap.height (Center.Native.Complex.CuspFilling.nativeFanHomeomorph ↑x)‖ < 1),
              ↑(Z
                    (ComplexGeometry.CuspFilling.filledMk Center.Native.Complex.CuspFilling.nativePeriodicFan
                      (ComplexGeometry.CuspFilling.scaledCorrection C 0) ρ hρ x)) =
                Center.Native.ToricCap.capMk ⟨Center.Native.Complex.CuspFilling.nativeFanHomeomorph ↑x, hx⟩
Center.Native.Complex.CuspFilling.native_filled_comparison_exists : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c),
  Nonempty (Center.Native.Complex.CuspFilling.NativeFilledComparison c hc)
Center.Native.Complex.CuspFilling.native_filled_comparison_puncture_exists : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c), Nonempty { D // D.attachment.filling.PunctureCompatible }
Center.Native.Complex.FixedCarrier.initialComparison : (c : ℂ) →
  (hc : Center.Native.Complex.AdmissibleConstant c) → Center.Native.Complex.CuspFilling.NativeFilledComparison c hc
```

## B08 reused suppliers (1 names, all resolve at the working head)

```text
@Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {c : ℂ},
  (∀ᶠ (z : ℂ) in nhdsWithin c {c}ᶜ, DifferentiableAt ℂ f z) → ContinuousAt f c → AnalyticAt ℂ f c
```

## B09 reused suppliers (3 names, all resolve at the working head)

```text
Center.Native.Complex.C5CorrectedFilling : (c : ℂ) → Center.Native.Complex.AdmissibleConstant c → Type 1
@Center.Native.Complex.FixedCarrier.RestrictedComparisonSpec : {c : ℂ} →
  {hc : Center.Native.Complex.AdmissibleConstant c} →
    Center.Native.Complex.CuspFilling.NativeFilledComparison c hc →
      Center.Native.Complex.FixedCarrier.AnalyticCenterData → Prop
@Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData_spec : ∀ {c : ℂ}
  {hc : Center.Native.Complex.AdmissibleConstant c} (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc),
  Center.Native.Complex.FixedCarrier.RestrictedComparisonSpec C
    (Center.Native.Complex.FixedCarrier.comparisonAnalyticCenterData C)
```

## B10 reused suppliers (10 names, all resolve at the working head)

```text
@Center.Native.Complex.CuspFilling.psi_annulus : ∀ {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
  (D : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) (r : ↑(Set.Ioo D.annulus.inner D.annulus.outer))
  (m : Center.Native.MappingTorus),
  (Center.Native.Complex.CuspFilling.psi D ⟨↑r, ⋯⟩) m =
    ((Center.Native.Complex.nativeBoundaryComparison D.annulus hc) (m, r)).1
@Center.Native.Complex.FixedCarrier.restrictedComparison_exists : ∀ {c : ℂ}
  {hc : Center.Native.Complex.AdmissibleConstant c} (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc),
  ∃ D, Center.Native.Complex.FixedCarrier.RestrictedComparisonSpec C D
@Center.Native.Complex.nativeBoundaryDelta_defect : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (θ : ℝ) (r : ↑(Set.Ioo P.inner P.outer)),
  Center.Native.Complex.nativeBoundaryDelta c P.R (θ + 1) ↑r -
      Center.Native.Complex.nativePeripheralLinear (Center.Native.Complex.nativeBoundaryDelta c P.R θ ↑r) =
    0
@Center.Native.Complex.nativeBoundaryDelta_explicit : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (θ : ℝ) (r : ↑(Set.Ioo P.inner P.outer)),
  Center.Native.Complex.nativeBoundaryDelta c P.R θ ↑r = Center.Native.Complex.nativeExplicitDelta c P.R θ ↑r
@Center.Native.Complex.nativeBoundaryTranslation_zero : ∀ {c : ℂ} (P : Center.Native.Complex.NativeAnnularParameters c)
  (hc : Center.Native.Complex.AdmissibleConstant c) (r : ↑(Set.Ioo P.inner P.outer)),
  ComplexGeometry.translationDefect Center.Native.Complex.nativeFullLattice Center.Native.Complex.nativePeripheralLinear
        Center.Native.Complex.nativePeripheralLattice (Center.Native.Complex.nativeBoundaryTranslation P hc r)
        (Center.Native.Complex.nativeBoundaryTranslationLift P hc r) =
      0 ∧
    ComplexGeometry.translationClass Center.Native.Complex.nativeFullLattice
          Center.Native.Complex.nativePeripheralLinear Center.Native.Complex.nativePeripheralLattice
          (Center.Native.Complex.nativeBoundaryTranslation P hc r) =
        0 ∧
      Center.Native.Complex.nativeRealCoinvariantEquiv
          (ComplexGeometry.translationClass Center.Native.Complex.nativeFullLattice
            Center.Native.Complex.nativePeripheralLinear Center.Native.Complex.nativePeripheralLattice
            (Center.Native.Complex.nativeBoundaryTranslation P hc r)) =
        ![0, 0]
Center.Native.Complex.nativeRealCoinvariantEquiv : ComplexGeometry.TranslationCoinvariants
    Center.Native.Complex.nativeFullLattice Center.Native.Complex.nativePeripheralLinear
    Center.Native.Complex.nativePeripheralLattice ≃ₗ[ℤ]
  Fin 2 → ℤ
Center.Native.Complex.nativeShearTranslation_class : ∀ (ell : ℤ),
  Center.Native.Complex.nativeRealCoinvariantEquiv
      (ComplexGeometry.translationClass Center.Native.Complex.nativeFullLattice
        Center.Native.Complex.nativePeripheralLinear Center.Native.Complex.nativePeripheralLattice
        (Center.Native.Complex.nativeShearTranslation ell)) =
    ![ell, 0]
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
@ComplexGeometry.realGaugeDelta : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type u_2} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type u_3} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  {R : ComplexGeometry.RealForm V W} →
                    (D : ComplexGeometry.RealAffineGaugeData R) →
                      [FiniteDimensional ℝ V] →
                        [FiniteDimensional ℂ W] →
                          [FiniteDimensional ℂ F] →
                            (a b : ℝ) → (y : ℝ → ℝ) → (∀ r ∈ Set.Ioo a b, D.height < y r) → ℝ × ↑(Set.Ioo a b) → V
@ComplexGeometry.realGaugeDelta_exact_covariance : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] {W : Type u_2} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [inst_5 : FiniteDimensional ℂ W] {F : Type u_3} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W}
  (D : ComplexGeometry.RealAffineGaugeData R) (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ)
  (r : ↑(Set.Ioo a b)),
  ComplexGeometry.realGaugeDelta D a b y hy (θ + 1, r) =
    ComplexGeometry.realGaugeDelta D a b y hy (θ, r) + D.nilpotent (ComplexGeometry.realGaugeDelta D a b y hy (θ, r))
```

## B11 reused suppliers (10 names, all resolve at the working head)

```text
Center.Native.ClosedCenter.HomologyReceipts : Center.Native.ClosedCenter → Prop
Center.Native.Complex.FixedCarrier.AnalyticCenterData.centerProjection : Center.Native.Complex.FixedCarrier.AnalyticCenterData →
  Center.Native.closedCenter.Space 0 → Center.Native.CompactBase
Center.Native.Complex.FixedCarrier.AnalyticCenterData.projection_equations : ∀
  (D : Center.Native.Complex.FixedCarrier.AnalyticCenterData),
  (D.centerProjection ∘ D.alpha = fun o => ↑(Center.Native.baseProjection o)) ∧
    D.centerProjection ∘ D.beta = D.projection
Center.Native.Complex.FixedCarrier.AnalyticCenterData.quotientDiffeomorph : (D :
    Center.Native.Complex.FixedCarrier.AnalyticCenterData) →
  let e := Subtype.val;
  let f := fun u => ↑(D.G u);
  { d //
    (∀ (o : Center.Native.OpenCenter), d (Glue.inl e f o) = D.alpha o) ∧
      (∀ (n : D.Cap), d (Glue.inr e f n) = D.beta n) ∧
        D.centerProjection ∘ ⇑d = Glue.lift (fun o => ↑(Center.Native.baseProjection o)) D.projection ⋯ }
Center.Native.Complex.FixedCarrier.initialComparison_punctureCompatible : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c),
  (Center.Native.Complex.FixedCarrier.initialComparison c hc).attachment.filling.PunctureCompatible
Center.Native.Complex.FixedCarrier.initialPunctureComparison : (c : ℂ) →
  (hc : Center.Native.Complex.AdmissibleConstant c) → { D // D.attachment.filling.PunctureCompatible }
Center.Native.Complex.FixedCarrier.literal_collar_not_holomorphic : ∀ (c : ℂ)
  (hc : Center.Native.Complex.AdmissibleConstant c) (δ : ℝ),
  0 < δ →
    δ < 1 →
      ∀ (f : ↥(Center.Native.Complex.CuspFilling.nativeEndOpen δ) → ↥(Center.Native.Complex.FixedCarrier.smallCap δ)),
        (∀ (q : ↥(Center.Native.Complex.FixedCarrier.smallOverlap δ)),
            ∃ (hq :
              Center.Native.Complex.FixedCarrier.smallEnd δ q ∈ Center.Native.Complex.CuspFilling.nativeEndOpen δ),
              f ⟨Center.Native.Complex.FixedCarrier.smallEnd δ q, hq⟩ =
                Center.Native.Complex.FixedCarrier.smallCollar δ q) →
          ¬ContMDiff (modelWithCornersSelf ℂ Center.Native.Complex.FixedCarrier.E₃) (modelWithCornersSelf ℂ (Fin 3 → ℂ))
              1 f
Center.Native.Complex.FixedCarrier.nativeAnalyticRealization : Center.Native.AnalyticRealization
  Center.Native.closedCenter
@Center.Native.Complex.FixedCarrier.native_height_rank_obstruction : ∀ {Y : Type} [inst : TopologicalSpace Y]
  [inst_1 : ChartedSpace Center.Native.Complex.FixedCarrier.E₃ Y]
  [IsManifold (modelWithCornersSelf ℝ Center.Native.Complex.FixedCarrier.E₃) (↑⊤) Y] (δ : ℝ)
  (x : ↥(Center.Native.Complex.FixedCarrier.smallCap δ)) (q : Y → ℂ)
  (F : ↥(Center.Native.Complex.FixedCarrier.smallCap δ) → Y),
  Center.Native.ToricCap.capHeight ↑x = 0 →
    MDiffAt q (F x) →
      Function.Surjective ⇑(mfderiv% q (F x)) →
        (q ∘ F =ᶠ[nhds x] fun n => ComplexManifold.flatRadial (2 * Real.pi) (Center.Native.ToricCap.capHeight ↑n)) →
          ¬IsLocalDiffeomorphAt (modelWithCornersSelf ℝ Center.Native.ModelSpace)
              (modelWithCornersSelf ℝ Center.Native.Complex.FixedCarrier.E₃) 1 F x
Center.Native.Complex.FixedCarrier.native_literal_height_not_holomorphic : ¬DifferentiableOn ℂ
    (fun w => ↑(1 / 2 / w.im) * Complex.exp (4 * ↑Real.pi * Complex.I * ↑w.re)) {w | 1 / 2 < w.im}
```
