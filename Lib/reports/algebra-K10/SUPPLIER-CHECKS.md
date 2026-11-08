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
