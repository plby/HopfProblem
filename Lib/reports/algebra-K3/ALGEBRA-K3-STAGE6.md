# K3 — Stage 6 receipt: mapping-torus translations

Model: Claude Opus 5.5, effort high. Date: 2026-10-24.

Worktree `/home/goblin/hopf-stage6-algebra-K3`, branch `seat/stage6-algebra-K3`, created from
`center/native` at `f396d6848f16b1d86a7badcaeb8b579389caef2d` (verified `git rev-parse HEAD` before the
first edit). Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_MAPPING_TORUS_TRANSLATIONS_LEDGER.md`,
SHA-256 `8dff6d7496333db3c343e6e8d0e48ab3597bdb9dd533da7642867710cae3d17a` (verified, equal to the
reviewed hash). Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-algebra-K3/lake.sh`
(`taskset -c 0-7`). Progress and resume notes: `PROGRESS.md` next to this file.

Amended ledger (2026-10-26, N33 only: `∀ t g x` → `∀ (t : ℝ) g x` in `interpolate`), independently
re-frozen GO: SHA-256 `52e52ef0664c1136a6c737c0c3d2221d680857f07931dae274fd9562cc45f138` (verified
before B33 by a fresh seat, Claude Opus 5.5, effort high, 2026-10-26, at head `dc7d1e66`). The other 52
records are byte-identical to the `8dff6d74…` text B01–B32 and B34–B53 were built against.

## Actual supplier signatures

Every existing API named in a `dependencies.HEAD` field of the ledger, `#check`ed against the head
`f396d684` (one file importing the six aggregate modules of ledger §4; exit 0, no error). All 67 names
resolve; the output is reproduced verbatim.

```text
@AddSubgroup.isAddQuotientCoveringMap_of_comm : ∀ {G : Type u_1} [inst : AddCommGroup G] [inst_1 : TopologicalSpace G]
  [IsTopologicalAddGroup G] (S : AddSubgroup G), IsDiscrete ↑S → IsAddQuotientCoveringMap QuotientAddGroup.mk ↥S
Center.Native.CuspCapData.capInclusion_collar : ∀ (D : Center.Native.CuspCapData) (ℓ : ℤ)
  (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  D.capInclusion ℓ (D.collar q) = D.inclusion ℓ (D.cuspEnd (Center.Native.cuspShear ℓ q.1, q.2))
Center.Native.CuspCapData.shearedCollar : (D : Center.Native.CuspCapData) →
  ℤ → Center.Native.MappingTorus × ↑Center.Native.Collar → D.Cap
@Center.Native.LatticeData.cuspShift : {n : ℕ} → Center.Native.LatticeData n → Center.Native.E n
Center.Native.M₀_sub_one_mulVec : ∀ (x : Center.Native.Λ), Matrix.mulVec (Center.Native.M₀ - 1) x = ![0, 0, x 1, -x 0]
Center.Native.M₀_sub_one_sq : (Center.Native.M₀ - 1) * (Center.Native.M₀ - 1) = 0
Center.Native.M₀ : Center.Native.M4
Center.Native.M₀ℝ_mulVec : ∀ (x : Fin 4 → ℝ), Center.Native.M₀ℝ.mulVec x = ![x 0, x 1, x 1 + x 2, -x 0 + x 3]
Center.Native.ToricCap.affineParam_glue : ∀ (x : Fin 4 → ℝ) (s r : ℝ),
  Center.Native.ToricCap.affineParam (Center.Native.M₀ℝ.mulVec x + Center.Native.paperData.cuspShift, s + 1, r) =
    Center.Native.ToricCap.affineParam (x, s, r)
Center.Native.ToricCap.affineParam : (Fin 4 → ℝ) × ℝ × ℝ → Fin 3 → ℂ
Center.Native.ToricCap.isotopy_add_one : ∀ (s : ℝ),
  Center.Native.ToricCap.isotopy (s + 1) =
    Center.Native.M₀ℝ.mulVec (Center.Native.ToricCap.isotopy s) - Center.Native.paperData.cuspShift
Center.Native.ToricCap.isotopy : ℝ → Fin 4 → ℝ
Center.Native.cuspShearHomeo : ℤ → Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus
Center.Native.cuspShear_mk : ∀ (ℓ : ℤ) (p : Center.Native.Torus 4 × ℝ),
  Center.Native.cuspShear ℓ (Quotient.mk'' p) = Quotient.mk'' ((Center.Native.shearHomeo ℓ) p)
Center.Native.paperData : Center.Native.LatticeData 4
Center.Native.shearVector_succ : ∀ (ℓ : ℤ) (s : ℝ),
  Center.Native.shearVector ℓ (s + 1) - Center.Native.M₀ℝ.mulVec (Center.Native.shearVector ℓ s) = fun i =>
    ↑((ℓ • Center.Native.eγ) i)
@CoveringQuotient.contMDiff_of_comp : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} {M : Type u_3}
  {Q : Type u_4} {G : Type u_5} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace 𝕜 E] [inst_3 : TopologicalSpace M]
  [inst_4 : ChartedSpace E M] [inst_5 : TopologicalSpace Q] [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G) {F : Type u_6} {H : Type u_7} {N : Type u_8} [inst_8 : NormedAddCommGroup F]
  [inst_9 : NormedSpace 𝕜 F] [inst_10 : TopologicalSpace H] [inst_11 : TopologicalSpace N] [inst_12 : ChartedSpace H N]
  (I : ModelWithCorners 𝕜 F H) (n : WithTop ℕ∞) [IsManifold (modelWithCornersSelf 𝕜 E) n M] {f : Q → N},
  ContMDiff (modelWithCornersSelf 𝕜 E) I n (f ∘ q) → ContMDiff (modelWithCornersSelf 𝕜 E) I n f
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
@DiscreteQuotient.chartedSpace : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → (L : Submodule ℤ E) → [DiscreteTopology ↥L] → ChartedSpace E (E ⧸ L)
@DiscreteQuotient.quotient_localHomeomorph : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] (L : Submodule ℤ E)
  [DiscreteTopology ↥L], IsLocalHomeomorph ⇑L.mkQ
@Finset.map_affineCombination : ∀ {k : Type u_1} {V : Type u_2} {P : Type u_3} [inst : Ring k] [inst_1 : AddCommGroup V]
  [inst_2 : Module k V] [S : AddTorsor V P] {ι : Type u_4} (s : Finset ι) {V₂ : Type u_5} {P₂ : Type u_6}
  [inst_3 : AddCommGroup V₂] [inst_4 : Module k V₂] [inst_5 : AddTorsor V₂ P₂] (p : ι → P) (w : ι → k),
  s.sum w = 1 → ∀ (f : P →ᵃ[k] P₂), f ((Finset.affineCombination k s p) w) = (Finset.affineCombination k s (⇑f ∘ p)) w
@Glue.chartedSpace : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      [inst : TopologicalSpace A] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : TopologicalSpace Y] →
            [Nonempty A] →
              [Nonempty X] →
                [Nonempty Y] →
                  {e : A → X} →
                    {f : A → Y} →
                      Topology.IsOpenEmbedding e →
                        Topology.IsOpenEmbedding f →
                          {E : Type u_4} →
                            [inst : TopologicalSpace E] →
                              [ChartedSpace E X] → [ChartedSpace E Y] → ChartedSpace E (Glue e f)
@Glue.continuous_lift : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} {Z : Type u_4} {e : A → X} {f : A → Y}
  [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y] [inst_2 : TopologicalSpace Z] (g : X → Z) (h : Y → Z)
  (hgh : ∀ (q : A), g (e q) = h (f q)), Continuous g → Continuous h → Continuous (Glue.lift g h hgh)
@Glue.inl_eq_inr : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} (e : A → X) (f : A → Y) (q : A),
  Glue.inl e f (e q) = Glue.inr e f (f q)
@Glue.isManifold : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace A]
  [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace Y] [inst_3 : Nonempty A] [inst_4 : Nonempty X]
  [inst_5 : Nonempty Y] {e : A → X} {f : A → Y} (he : Topology.IsOpenEmbedding e) (hf : Topology.IsOpenEmbedding f)
  {𝕜 : Type u_4} [inst_6 : NontriviallyNormedField 𝕜] {E : Type u_5} [inst_7 : NormedAddCommGroup E]
  [inst_8 : NormedSpace 𝕜 E] [inst_9 : ChartedSpace E X] [inst_10 : ChartedSpace E Y] (n : WithTop ℕ∞)
  [IsManifold (modelWithCornersSelf 𝕜 E) n X] [IsManifold (modelWithCornersSelf 𝕜 E) n Y],
  ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (Glue.transitionLR he f) (Set.range e) →
    ContMDiffOn (modelWithCornersSelf 𝕜 E) (modelWithCornersSelf 𝕜 E) n (Glue.transitionRL hf e) (Set.range f) →
      IsManifold (modelWithCornersSelf 𝕜 E) n (Glue e f)
@Glue.isOpenEmbedding_inl : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} {e : A → X} {f : A → Y}
  [inst : TopologicalSpace A] [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace Y],
  Topology.IsOpenEmbedding e → Topology.IsOpenEmbedding f → Topology.IsOpenEmbedding (Glue.inl e f)
@Glue.isOpenEmbedding_inr : ∀ {A : Type u_1} {X : Type u_2} {Y : Type u_3} {e : A → X} {f : A → Y}
  [inst : TopologicalSpace A] [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace Y],
  Topology.IsOpenEmbedding e → Topology.IsOpenEmbedding f → Topology.IsOpenEmbedding (Glue.inr e f)
@Glue.lift : {A : Type u_1} →
  {X : Type u_2} →
    {Y : Type u_3} →
      {Z : Type u_4} →
        {e : A → X} → {f : A → Y} → (g : X → Z) → (h : Y → Z) → (∀ (q : A), g (e q) = h (f q)) → Glue e f → Z
@Homeomorph.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {M' : Type u_3} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace M'] →
          [inst_2 : TopologicalSpace H] → [ChartedSpace H M] → M ≃ₜ M' → ChartedSpace H M'
@IsCoveringMap.eq_of_comp_eq : ∀ {E : Type u_1} {X : Type u_2} [inst : TopologicalSpace E] [inst_1 : TopologicalSpace X]
  {f : E → X},
  IsCoveringMap f →
    ∀ {A : Type u_3} [inst_2 : TopologicalSpace A] {g₁ g₂ : A → E} [PreconnectedSpace A],
      Continuous g₁ → Continuous g₂ → f ∘ g₁ = f ∘ g₂ → ∀ (a : A), g₁ a = g₂ a → g₁ = g₂
@IsCoveringMap.existsUnique_continuousMap_lifts : ∀ {E : Type u_1} {X : Type u_2} {A : Type u_3}
  [inst : TopologicalSpace E] [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace A] {p : E → X},
  IsCoveringMap p →
    ∀ [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (f : C(A, X)) (a₀ : A) (e₀ : E),
      p e₀ = f a₀ → ∃! F, F a₀ = e₀ ∧ p ∘ ⇑F = ⇑f
@IsLocalHomeomorph.chartedSpace : {H : Type u_1} →
  {M : Type u_2} →
    {M' : Type u_3} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace M'] →
          [inst_2 : TopologicalSpace H] →
            [ChartedSpace H M] → {f : M → M'} → IsLocalHomeomorph f → Function.Surjective f → ChartedSpace H M'
@IsZLattice.isCompact_range_of_periodic : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : TopologicalSpace F] (L : Submodule ℤ E)
  [inst_4 : DiscreteTopology ↥L] [IsZLattice ℝ L] (f : E → F),
  Continuous f → (∀ (z w : E), w ∈ L → f (z + w) = f z) → IsCompact (Set.range f)
IsZLattice : (K : Type u_1) →
  [inst : NormedField K] →
    {E : Type u_2} →
      [inst_1 : NormedAddCommGroup E] → [NormedSpace K E] → (L : Submodule ℤ E) → [DiscreteTopology ↥L] → Prop
@MappingTorus.SquareZeroWinding.Data.monodromy_zpow : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] (D : MappingTorus.SquareZeroWinding.Data V) (k : ℤ),
  D.monodromy.toHomeomorph ^ k = (D.torusContinuousAddEquiv k).toHomeomorph
@MappingTorus.SquareZeroWinding.Data.shear : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (D : MappingTorus.SquareZeroWinding.Data V) →
        ℤ → MappingTorus.Torus D.monodromy.toHomeomorph ≃ₜ MappingTorus.Torus D.monodromy.toHomeomorph
@MappingTorus.SquareZeroWinding.Data.translationCocycle : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (D : MappingTorus.SquareZeroWinding.Data V) → MappingTorus.TranslationCocycle D.monodromy
@MappingTorus.SquareZeroWinding.Data.windingLift_add_int_sub_linearEquiv_neg : ∀ {V : Type u_1}
  [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] (D : MappingTorus.SquareZeroWinding.Data V) (t : ℝ) (n : ℤ),
  D.windingLift (t + ↑n) - (D.linearEquiv (-n)) (D.windingLift t) =
    ↑n • D.vector - ↑(n * (n - 1) / 2) • D.nilpotent D.vector
@MappingTorus.SquareZeroWinding.Data.windingShift_add_int : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] (D : MappingTorus.SquareZeroWinding.Data V) (t : ℝ) (n : ℤ),
  D.windingShift (t + ↑n) = (D.monodromy.toHomeomorph ^ (-n)) (D.windingShift t)
MappingTorus.SquareZeroWinding.Data : (V : Type u_1) → [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → Type u_1
@MappingTorus.TranslationCocycle.base_shear : ∀ {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X]
  {monodromy : X ≃ₜ+ X} [inst_2 : IsTopologicalAddGroup X] (C : MappingTorus.TranslationCocycle monodromy) (ell : ℤ)
  (z : MappingTorus.Torus monodromy.toHomeomorph),
  (MappingTorus.base monodromy.toHomeomorph) ((C.shear ell) z) = (MappingTorus.base monodromy.toHomeomorph) z
@MappingTorus.TranslationCocycle.cylinder_deck : ∀ {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : AddCommGroup X]
  {monodromy : X ≃ₜ+ X} (C : MappingTorus.TranslationCocycle monodromy) (ell n : ℤ) (p : ℝ × X),
  C.cylinder ell (MappingTorus.deck monodromy.toHomeomorph n p) =
    MappingTorus.deck monodromy.toHomeomorph n (C.cylinder ell p)
@MappingTorus.TranslationCocycle.shear_add_apply : ∀ {X : Type u_1} [inst : TopologicalSpace X]
  [inst_1 : AddCommGroup X] {monodromy : X ≃ₜ+ X} [inst_2 : IsTopologicalAddGroup X]
  (C : MappingTorus.TranslationCocycle monodromy) (m n : ℤ) (z : MappingTorus.Torus monodromy.toHomeomorph),
  (C.shear (m + n)) z = (C.shear m) ((C.shear n) z)
@MappingTorus.TranslationCocycle.shear : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    [inst_1 : AddCommGroup X] →
      {monodromy : X ≃ₜ+ X} →
        [IsTopologicalAddGroup X] →
          MappingTorus.TranslationCocycle monodromy →
            ℤ → MappingTorus.Torus monodromy.toHomeomorph ≃ₜ MappingTorus.Torus monodromy.toHomeomorph
@MappingTorus.TranslationCocycle : {X : Type u_1} →
  [inst : TopologicalSpace X] → [inst_1 : AddCommGroup X] → X ≃ₜ+ X → Type u_1
@MappingTorus.base_mk : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X) (p : ℝ × X),
  (MappingTorus.base f) (MappingTorus.mk f p) = ↑p.1
@MappingTorus.conjugate_mk : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  (e : X ≃ₜ Y) (f : X ≃ₜ X) (p : ℝ × X),
  (MappingTorus.conjugate e f) (MappingTorus.mk f p) = MappingTorus.mk (MappingTorus.conj e f) (p.1, e p.2)
@MappingTorus.conjugate : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        (e : X ≃ₜ Y) → (f : X ≃ₜ X) → MappingTorus.Torus f ≃ₜ MappingTorus.Torus (MappingTorus.conj e f)
@MappingTorus.deck_add : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X) (m n : ℤ) (p : ℝ × X),
  MappingTorus.deck f (m + n) p = MappingTorus.deck f m (MappingTorus.deck f n p)
@MappingTorus.deck : {X : Type u_1} → [inst : TopologicalSpace X] → X ≃ₜ X → ℤ → ℝ × X → ℝ × X
@MappingTorus.intervalHomeomorph : {X : Type u_1} →
  [inst : TopologicalSpace X] →
    (f : X ≃ₜ X) → (a : ℝ) → { q // (MappingTorus.base f) q ≠ ↑a } ≃ₜ ↑(Set.Ioo a (a + 1)) × X
@MappingTorus.mk_eq_mk_iff : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X) (p q : ℝ × X),
  MappingTorus.mk f p = MappingTorus.mk f q ↔ ∃ n, q.1 = p.1 + ↑n ∧ q.2 = (f ^ (-n)) p.2
@MappingTorus.mk_open : ∀ {X : Type u_1} [inst : TopologicalSpace X] (f : X ≃ₜ X), IsOpenMap (MappingTorus.mk f)
@MappingTorus.orbitSetoid : {X : Type u_1} → [inst : TopologicalSpace X] → X ≃ₜ X → Setoid (ℝ × X)
@Module.End.oneAddSMulEquiv : {R : Type u_1} →
  {M : Type u_2} →
    [inst : CommRing R] →
      [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → (N : Module.End R M) → N * N = 0 → R → M ≃ₗ[R] M
@Module.End.oneAddSMul_mul_oneAddSMul : ∀ {R : Type u_1} {M : Type u_2} [inst : CommRing R] [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] {N : Module.End R M},
  N * N = 0 → ∀ (s t : R), N.oneAddSMul s * N.oneAddSMul t = N.oneAddSMul (s + t)
@Module.finrank_prod : ∀ {R : Type u_1} {M : Type u_2} {M' : Type u_3} [inst : Semiring R] [inst_1 : AddCommMonoid M]
  [inst_2 : AddCommMonoid M'] [inst_3 : Module R M] [inst_4 : Module R M'] [StrongRankCondition R] [Module.Free R M]
  [Module.Free R M'] [Module.Finite R M] [Module.Finite R M'],
  Module.finrank R (M × M') = Module.finrank R M + Module.finrank R M'
@PartitionOfUnity.exists_isSubordinate : ∀ {ι : Type u_1} {X : Type u_2} [inst : TopologicalSpace X] {s : Set X}
  [NormalSpace X] [ParacompactSpace X],
  IsClosed s → ∀ (U : ι → Set X), (∀ (i : ι), IsOpen (U i)) → s ⊆ ⋃ i, U i → ∃ f, f.IsSubordinate U
@ProperSMul.isCompact_setOfPred_inter_nonempty : ∀ {X : Type u_1} [inst : TopologicalSpace X] {G : Type u_2}
  [inst_1 : Group G] [inst_2 : MulAction G X] [inst_3 : TopologicalSpace G] [ProperSMul G X] {U V : Set X},
  IsCompact U → IsCompact V → IsCompact {g | (g • U ∩ V).Nonempty}
@SmoothPartitionOfUnity.exists_isSubordinate : ∀ {ι : Type u_1} {E : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {H : Type u_3} [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u_4}
  [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [FiniteDimensional ℝ E] [IsManifold I (↑⊤) M] [T2Space M]
  [SigmaCompactSpace M] {s : Set M},
  IsClosed s → ∀ (U : ι → Set M), (∀ (i : ι), IsOpen (U i)) → s ⊆ ⋃ i, U i → ∃ f, f.IsSubordinate U
@Submodule.Quotient.eq : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : Module R M]
  (p : Submodule R M) {x y : M}, Submodule.Quotient.mk x = Submodule.Quotient.mk y ↔ x - y ∈ p
@Submodule.Quotient.equiv : {R : Type u_1} →
  [inst : Ring R] →
    {R₂ : Type u_2} →
      [inst_1 : Ring R₂] →
        {σ₁₂ : R →+* R₂} →
          {σ₂₁ : R₂ →+* R} →
            [inst_2 : RingHomInvPair σ₁₂ σ₂₁] →
              [inst_3 : RingHomInvPair σ₂₁ σ₁₂] →
                {M : Type u_3} →
                  {N : Type u_4} →
                    [inst_4 : AddCommGroup M] →
                      [inst_5 : Module R M] →
                        [inst_6 : AddCommGroup N] →
                          [inst_7 : Module R₂ N] →
                            (P : Submodule R M) →
                              (Q : Submodule R₂ N) →
                                (f : M ≃ₛₗ[σ₁₂] N) → Submodule.map (↑f) P = Q → (M ⧸ P) ≃ₛₗ[σ₁₂] N ⧸ Q
@Submodule.Quotient.mk_eq_zero : ∀ {R : Type u_1} {M : Type u_2} {x : M} [inst : Ring R] [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] (p : Submodule R M), Submodule.Quotient.mk x = 0 ↔ x ∈ p
@Submodule.continuous_mkQ : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] [inst_3 : TopologicalSpace M] (S : Submodule R M), Continuous ⇑S.mkQ
@exists_contMDiffMap_one_nhds_of_subset_interior : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u_3}
  [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [FiniteDimensional ℝ E] [IsManifold I (↑⊤) M] {n : ℕ∞}
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M] {s t : Set M},
  IsClosed s →
    s ⊆ interior t → ∃ f, (∀ᶠ (x : M) in nhdsSet s, f x = 1) ∧ (∀ x ∉ t, f x = 0) ∧ ∀ (x : M), f x ∈ Set.Icc 0 1
@exists_contMDiffMap_zero_one_nhds_of_isClosed : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u_3}
  [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [FiniteDimensional ℝ E] [IsManifold I (↑⊤) M] {n : ℕ∞}
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M] {s t : Set M},
  IsClosed s →
    IsClosed t →
      Disjoint s t →
        ∃ f, (∀ᶠ (x : M) in nhdsSet s, f x = 0) ∧ (∀ᶠ (x : M) in nhdsSet t, f x = 1) ∧ ∀ (x : M), f x ∈ Set.Icc 0 1
```

## Boundaries

Per boundary: commit, outputs, focused check, axiom line (`#print axioms` of every public output of
the boundary, from a separate file importing the destination module).

### B01 — `Lib.Topology.MappingTorus.LatticeModel`

- commit: `20c97398`
- outputs (22): Data image Coinvariants Fibre fibreMonodromy fibreMonodromy_mk affine affine_apply affine_symm_apply positiveSetoid Total point mk_positive sectionGroup Section Isotopic sectionGroup_carrier mk lattice monodromy integral integral_apply
- focused check: `lake.sh build Lib.Topology.MappingTorus.LatticeModel` → `Build completed successfully (8733 jobs).`
- axioms (22 names): 22 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: helper: `Data.map_monodromy_lattice` (the monodromy maps the lattice onto itself).

### B02 — `Lib.Topology.Covering.LatticeLifting`

- commit: `e412975a`
- outputs (3): lattice_covering lattice_smooth lattice_disjoint_balls
- focused check: `lake.sh build Lib.Topology.Covering.LatticeLifting` → `Build completed successfully (8735 jobs).`
- axioms (3 names): 3 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: private helpers: real versions of the discrete-quotient smoothness lemmas of `Lib/Topology/Covering/Quotient.lean` (which are stated over ℂ).

### B03 — `Lib.Topology.Covering.LatticeLifting`

- commit: `bf807d59`
- outputs (3): fibre_topology compact_fundamental_domain parallelepiped_surjective
- focused check: `lake.sh build Lib.Topology.Covering.LatticeLifting` → `Build completed successfully (8735 jobs).`
- axioms (3 names): 3 [propext, Classical.choice, Quot.sound]; no axioms: 0

### B04 — `Lib.Topology.MappingTorus.LatticeModelManifold`

- commit: `6563214b`
- outputs (11): total_topology total_covering total_projection_surjective totalChartedSpace total_smooth base base_mk base_bundle positive_deck_free positive_deck_proper total_dimension
- focused check: `lake.sh build Lib.Topology.MappingTorus.LatticeModelManifold` → `Build completed successfully (8736 jobs).`
- axioms (11 names): 11 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: `totalChartedSpace` carries `@[instance_reducible]` (reducibility hint, as on `IsLocalHomeomorph.chartedSpace`; silences the class-def reducibility warning). Public helpers: `affineLift` (+`_apply`, `_symm_apply`, `_zpow_add`, `_zpow_contDiff`), `monodromy_mem`, `monodromy_symm_mem`, `monodromy_zpow_mem`, `monodromy_zpow_linear`, `monodromy_zpow_add`, `mkQ_affineLift_zpow`, `point_eq_point_iff`, `projection` (+`_apply`), `point_surjective`, `continuous_point`, `isOpenMap_point`, `deckPerm` (+`_apply`, `_mem`), `deckGroup`, `deckGroup_smooth`, `projection_isQuotientCoveringMap`, `torusHomeomorph` (+`_point`, `_base`).

### B05 — `Lib.Topology.Covering.LatticeLifting`

- commit: `98ea5de0`
- outputs (3): lift_unique lifts_differ lift_smooth
- focused check: `lake.sh build Lib.Topology.Covering.LatticeLifting` → `Build completed successfully (8735 jobs).`
- axioms (3 names): 3 [propext, Classical.choice, Quot.sound]; no axioms: 0

### B06 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `80bdc3d6`
- outputs (7): translation translation_mk translation_laws translation_descent_iff translation_joint translation_smooth translation_unique
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (7 names): 7 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: Public helpers: `affine_add`, `affine_zpow_add`, `section_zpow`, `point_injective`, `translate_respects`, `translateMap` (+`_point`), `isOpenQuotientMap_point`, `exists_smooth_local_lift`, `contMDiff_of_comp_projection`, `isOpenEmbedding_point_Ioo`. Imports added to the existing file: `Lib.Topology.Covering.LatticeLifting`, `Lib.Topology.MappingTorus.LatticeModelManifold`, `Lib.Topology.MappingTorus.AffineQuotient` (ledger `imports.production`).

### B07 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `ec503e4c`
- outputs (1): defect_constant
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (1 names): 1 [propext, Classical.choice, Quot.sound]; no axioms: 0

### B08 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `481ace6a`
- outputs (3): defect defect_lift lift_change
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (3 names): 3 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: Public helper: `exists_lift`.

### B09 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `d02d7369`
- outputs (4): defectHom defectHom_apply defect_zero_iff defect_zero_smooth_iff
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (4 names): 4 [propext, Classical.choice, Quot.sound]; no axioms: 0

### B10 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `a2c84a84`
- outputs (2): smooth_recurrence defect_surjective_smooth
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (2 names): 2 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: The cutoff is `Real.smoothTransition` rescaled (the ledger names `exists_contMDiffMap_zero_one_nhds_of_isClosed`; the elementary cutoff is used instead, no interface change). Private helpers: `cutoff₀` and its three properties.

### B11 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `4230b84b`
- outputs (1): defect_isotopy
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (1 names): 1 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: Public helper: `ordConnected_spaces` (an order-connected nonempty set of reals is contractible and locally path-connected); private `lattice_constant`.

### B12 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `35afc99f`
- outputs (5): SmoothIsotopic isotopic_iff smoothIsotopic_iff isotopyClassEquiv isotopyClassEquiv_mk
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (5 names): 5 [propext, Classical.choice, Quot.sound]; no axioms: 0
- note: Public helpers: `exists_adjust`, `interpolate_covariant`.

### B13 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `fe6de720`
- outputs (7): interval_joint_lift familySection familySection_apply interval_joint_zero interval_joint_isotopy interval_smooth_lift interval_joint_smooth_isotopy
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]

### B14 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `d6245705`
- outputs (21): character character_mk Intertwiner fibreMap coinvariantMap fibreMap_mk coinvariantMap_mk sectionMap sectionMap_apply defect_natural affineConjugacy affineConjugacy_mk affineConjugacy_translation identity_character_not_injective neg_identity_coinvariants neg_identity_coinvariants_mk mk realMap latticeMap latticeMap_apply commute
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (21 names): 21 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `descend_zpow`, `descend` (+`descend_point`) — a jointly continuous family of fibre homeomorphisms intertwining the affine monodromies descends; `Intertwiner.map_lattice`, `latticeMap_integral`, `map_image`, `fibreMap_monodromy`.

### B15 — `Lib.Topology.MappingTorus.TranslationDefect`

- commit: `db95fedb`
- outputs (1): relative_defect_laws
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationDefect` → `Build completed successfully (8816 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B16 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `5e61ab4a`
- outputs (3): polynomial polynomial_recurrence polynomial_smooth
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (3 names): 3 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helper: `monodromy_nilpotent` (M fixes M v − v under the square-zero hypothesis).

### B17 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `4ef2ae96`
- outputs (1): polynomial_integer
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B18 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `beaf29e8`
- outputs (1): polynomial_section
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B19 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `2d4ddd2b`
- outputs (6): untwist untwist_mk untwist_conjugacy polynomial_untwist polynomial_natural untwist_symm_mk
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (6 names): 6 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `contMDiff_total_of_comp`, `untwist_smooth`.

### B20 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `64238523`
- outputs (2): constant_conjugacy constant_conjugacy_exists
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### B21 — `Lib.Topology.MappingTorus.AffineUntwisting`

- commit: `d4c63ee7`
- outputs (1): smooth_untwist
- focused check: `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` → `Build completed successfully (8820 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B22 — `Lib.Topology.MappingTorus.TranslationCollar`

- commit: `0ae49041`
- outputs (6): cutoff cutoff_mk cutoff_joint collar_converse cutoff_smooth cutoff_boundary
- focused check: `lake.sh build Lib.Topology.MappingTorus.TranslationCollar` → `Build completed successfully (8821 jobs).`
- axioms (6 names): 6 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `scaledSection` (+`_apply`, `_neg`).

### B23 — `Lib.Topology.Collar.Extension Lib.Geometry.Manifold.Collar.Extension`

- commit: `8f1a4658`
- outputs (8): Isotopy boundary_extension smooth_extension mk maps eval invEval initial
- focused check: `lake.sh build Lib.Topology.Collar.Extension Lib.Geometry.Manifold.Collar.Extension` → `Build completed successfully (2752 jobs).`
- axioms (8 names): 8 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `extendMap` (+`_apply`, `_of_not_mem`, `_of_not_mem_image`), `continuous_extendMap`, `extendHomeomorph` (+`_apply`, `_symm_apply`), `symm_apply_of_not_mem`, `extend_family`; private `contMDiff_extendMap`. The topological file omits `open scoped ContDiff Manifold BigOperators` (its recorded Mathlib imports do not provide these namespaces; no declaration uses them).

### B24 — `Lib.Topology.Collar.Extension Lib.Topology.MappingTorus.TranslationCollar`

- commit: `ceaf1257`
- outputs (3): open_end_extension joint_end_correction smooth_joint_end_correction
- focused check: `lake.sh build Lib.Topology.Collar.Extension Lib.Topology.MappingTorus.TranslationCollar` → `Build completed successfully (8823 jobs).`
- axioms (3 names): 3 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `familyScaled`, `familyCutoff` (+`_mk`, `_joint`); private `radialCutoff` (+3 lemmas), `endSection`. Imports added to TranslationCollar per ledger: `Lib.Topology.Collar.Extension`, `Lib.Geometry.Manifold.Collar.Extension`.

### B25 — `Lib.Topology.Collar.Extension`

- commit: `5707edc8`
- outputs (1): end_family_extension
- focused check: `lake.sh build Lib.Topology.Collar.Extension` → `Build completed successfully (1401 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B26 — `Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding`

- commit: `d704a621`
- outputs (15): compatibleHomeomorph compatibleHomeomorph_inl compatibleHomeomorph_inr smooth_of_piecewise SmoothCharts emptyGlueHomeomorph emptyGlueHomeomorph_apply gluingCharts smoothCharts smoothCharts_charts compatible_smooth mk charts left right
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding` → `Build completed successfully (8707 jobs).`
- axioms (15 names): 15 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `chartAt_inl_eq`, `chartAt_inr_eq_of_not_mem`, `chartAt_inr_eq_of_mem`, `isLocalDiffeomorph_of_openEmbedding`, `contMDiffAt_extChartAt_comp_of_eventuallyEq`, `homeomorph_chartAt_eventuallyEq`, `contMDiffAt_openEmbedding_symm`, `gluingCharts_left`, `gluingCharts_right`; private `contMDiffAt_of_comp_localDiffeo`, `smooth_of_piecewise'` (universe-general form used by `compatible_smooth`, whose pieces live in independent universes). Import `Mathlib.Data.Real.Basic` added to the topological gluing file per ledger.

### B27 — `Lib.Topology.Gluing.OpenEmbedding`

- commit: `6f669289`
- outputs (1): inner_agreement
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding` → `Build completed successfully (1061 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B28 — `Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding`

- commit: `f9e050b2`
- outputs (4): shrinkHomeomorph shrinkHomeomorph_inl shrinkHomeomorph_inr shrink_smooth
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding` → `Build completed successfully (8707 jobs).`
- axioms (4 names): 4 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `shrinkCap` (+`_of_mem`, `_val`).

### B29 — `Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding`

- commit: `29eaa2bb`
- outputs (4): compareShrunk compareShrunk_inl compareShrunk_inr compareShrunk_smooth
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding Lib.Geometry.Manifold.Gluing.OpenEmbedding` → `Build completed successfully (8707 jobs).`
- axioms (4 names): 4 axioms: [propext, Classical.choice, Quot.sound]

### B30 — `Lib.Topology.Equivariant.AffineSections`

- commit: `2756defa`
- outputs (2): finite_fixed affine_weighted_sum
- focused check: `lake.sh build Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2384 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### B31 — `Lib.Topology.Equivariant.AffineSections`

- commit: `b8bca773`
- outputs (3): PreciseSlices saturation local_section
- focused check: `lake.sh build Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2384 jobs).`
- axioms (3 names): 2 axioms: [propext, Classical.choice, Quot.sound]; 1 no axioms
- note: Public helper: `affine_mul` (the affine action of a cocycle composes).

### B32 — `Lib.Topology.Equivariant.AffineSections`

- commit: `308e8609`
- outputs (1): continuous_section
- focused check: `lake.sh build Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2384 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B33 — `Lib.Topology.Equivariant.AffineSections`

- commit: `00ce7fa4` (against the amended ledger `52e52ef0…cc45f138`)
- outputs (2): interpolate smooth_interpolation
- focused check: `lake.sh build Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2384 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]
- note: signatures byte-exact to the amended record modulo whitespace (`#check` shows `∀ (t : ℝ) (g : G) (x : U)`). The recorded production imports do not provide the manifold calculus lemmas for products, sums and scalar products (`ContMDiff.smul`, `contMDiff_fst`, …); `smooth_interpolation` is proved in charts from `contMDiffAt_iff`, `extChartAt_prod` and `ModelWithCorners.range_prod` with the `ContDiffWithinAt` calculus, so no import was added. History: first returned to Stage 5 because the original record's `∀ t` elaborated with `t : ℕ` (false with truncated subtraction); fixed by the amendment. N36/N38 were implemented without N33 and are unchanged.

### B34 — `Lib.Topology.Equivariant.AffineSections`

- commit: `b123f801`
- outputs (1): proper_slices
- focused check: `lake.sh build Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2384 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]
- note: `open Pointwise in` is local to the proof (set translates `g • K`); the recorded statement does not use it.

### B35 — `Lib.Geometry.Manifold.Equivariant.AffineSections Lib.Topology.Equivariant.AffineSections`

- commit: `1907a02e`
- outputs (2): invariant_partition finite_quotient_compact_preimage
- focused check: `lake.sh build Lib.Geometry.Manifold.Equivariant.AffineSections Lib.Topology.Equivariant.AffineSections` → `Build completed successfully (2754 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `smul_mem_saturation`, `isOpen_saturation`, `locallyFinite_translates`, `invariant_bump`.

### B36 — `Lib.Geometry.Manifold.Equivariant.AffineSections`

- commit: `8a41f028`
- outputs (1): smooth_section
- focused check: `lake.sh build Lib.Geometry.Manifold.Equivariant.AffineSections` → `Build completed successfully (2754 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]
- note: N36 lists N33 (returned) as a backward node; this proof uses neither N33 declaration.

### B37 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `25633e84`
- outputs (22): Data Fibre fibreAction fibreAction_mk cocycles coboundary coboundary_apply H1 sections lift_cocycle defectHom defectHom_lift Homotopic homotopy_invariance lift_change cocycles_carrier sections_carrier mk lattice realAction integralAction integral_apply
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (22 names): 22 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `map_lattice`, `toLatticeData` (the trivial-monodromy lattice datum, to reuse the lifting results), `exists_lift`, `cocycle_class_eq`; private `classOf`, `classOf_lift`.

### B38 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `596f6305`
- outputs (7): realize homotopic_iff classification classification_mk SmoothHomotopic smooth_homotopic_iff realize_smooth
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]
- note: N38 lists N33 (returned) as a backward node; this proof uses neither N33 declaration (the real-parameter interpolation is `interpolate_equivariant` here). Public helpers: `cocycle_real`, `sectionOf`, `exists_adjust`, `interpolate_equivariant`.

### B39 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `689041c0`
- outputs (5): peripheralData restriction restriction_apply restriction_defect restriction_homotopy
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (5 names): 5 axioms: [propext, Classical.choice, Quot.sound]

### B40 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `76d48570`
- outputs (2): restriction_smooth restriction_smooth_homotopy
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### B41 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `4692f78d`
- outputs (1): finite_order_norm
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B42 — `Lib.Topology.Equivariant.TranslationCocycles`

- commit: `52cce0e7`
- outputs (2): quotientTranslation quotientTranslation_mk
- focused check: `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` → `Build completed successfully (8819 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### B43 — `Lib.Topology.MappingTorus.Convention`

- commit: `e96ac00a`
- outputs (3): conventionHomeomorph conventionHomeomorph_mk conventionHomeomorph_base
- focused check: `lake.sh build Lib.Topology.MappingTorus.Convention` → `Build completed successfully (8821 jobs).`
- axioms (3 names): 3 axioms: [propext, Classical.choice, Quot.sound]

### B44 — `Lib.Topology.MappingTorus.Convention`

- commit: `1cbcd4c2`
- outputs (5): translationCocycle translationCocycle_shift linearConvention linearConvention_mk translation_transport
- focused check: `lake.sh build Lib.Topology.MappingTorus.Convention` → `Build completed successfully (8821 jobs).`
- axioms (5 names): 5 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helpers: `torusCongr` (+`_mk`), `affine_zero_symm`.

### B45 — `Lib.Topology.MappingTorus.Convention`

- commit: `84c4ef0f`
- outputs (9): windingData windingData_polynomial windingData_monodromy windingBridge windingBridge_mk windingBridge_shear windingData_lattice windingData_nilpotent windingData_vector
- focused check: `lake.sh build Lib.Topology.MappingTorus.Convention` → `Build completed successfully (8821 jobs).`
- axioms (9 names): 9 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helper: `affine_zero_symm_winding`.

### B46 — `Lib.Topology.MappingTorus.Convention`

- commit: `f0d04bc9`
- outputs (11): inverseData inverseData_lattice inverseData_monodromy inverseData_integral inverse_image inverseCoinvariants inverseCoinvariants_mk reverseSection reverseSection_apply reverse_defect reverse_lift_defect
- focused check: `lake.sh build Lib.Topology.MappingTorus.Convention` → `Build completed successfully (8821 jobs).`
- axioms (11 names): 11 axioms: [propext, Classical.choice, Quot.sound]
- note: Public helper: `inverse_fibreMonodromy`.

### B47 — `Lib.Topology.Gluing.OpenEmbedding`

- commit: `5b626d90`
- outputs (4): reparamHomeomorph reparam_forward reparamHomeomorph_inl reparamHomeomorph_inr
- focused check: `lake.sh build Lib.Topology.Gluing.OpenEmbedding` → `Build completed successfully (1061 jobs).`
- axioms (4 names): 3 axioms: [propext, Classical.choice, Quot.sound]; 1 axioms: [Quot.sound]

### B48 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `2bd6d6ff`
- outputs (14): integerLattice mem_integerLattice realMonodromy realMonodromy_apply integralMonodromy integralMonodromy_apply nativeData nativeDiscrete nativeFull latticeCoordinates latticeCoordinates_apply image_coordinates coinvariantCoordinates coinvariantCoordinates_mk
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (14 names): 14 axioms: [propext, Classical.choice, Quot.sound]
- note: Private devices: `realMonodromy_mem`, `firstTwo` (+`_apply`, `_surjective`), `image_eq_ker`.

### B49 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `3abe7784`
- outputs (9): fibreCoordinates fibreCoordinates_mk nativeHomeomorph nativeHomeomorph_mk shearSection shearSection_apply shear_polynomial native_shear_agreement shear_full_class
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (9 names): 9 axioms: [propext, Classical.choice, Quot.sound]
- note: Private devices: `toTorusHom`, `toTorus_eq_iff`, `fibreMap` (+`_mk`, `_continuous`, `_bijective`), `fibreCoordinates_affine`, `glue_zpow`, `glue_mem`.

### B50 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `ad28fdd8`
- outputs (7): nativeTranslation native_classification native_smooth_classification nativeTotalChartedSpace nativeChartedSpace native_chart_compatibility nativeTranslation_smooth
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]
- note: Private devices: `sub_smooth`, `pushed_homeomorph_smooth`.

### B51 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `bc103294`
- outputs (2): native_untwisting_polynomial native_affineParam
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### B52 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `bc08c246`
- outputs (1): forward_attachment
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (1 names): 1 axioms: [propext, Classical.choice, Quot.sound]

### B53 — `Center.Native.Algebra.MappingTorusTranslations`

- commit: `ddf31a9a`
- outputs (4): attachment TranslationGluing native_gluing_comparison native_smooth_gluing_of_extension
- focused check: `lake.sh build Center.Native.Algebra.MappingTorusTranslations` → `Build completed successfully (8888 jobs).`
- axioms (4 names): 4 axioms: [propext, Classical.choice, Quot.sound]
- note: Private devices: `capMap` (+`_apply`, `_of_mem`, `_of_not_mem`, `continuous_capMap`, `contMDiff_capMap`), `compareAlong` (+`_inr`), `continuous_attachment`. Proof route: the open center has no unconditional `T2Space` instance (its Hausdorffness is `OpenCenterHypotheses.t2Space`), so `joint_end_correction` is applied on the end `A_{M₀,c₀} × (0,1)` itself (Hausdorff by `total_topology`) with `e = id`, and its time-one map is extended to the open center by `Collar.extendHomeomorph` through `φ₀ ∘ (nativeHomeomorph × id)` using `hclosed`; the gluing comparison is done along the open embedding `D.collar` directly (`compareAlong`, the same construction as `Glue.compareShrunk`, whose subset-form overlap `B ⊆ C` does not match `Glue _ D.collar`). No signature, hypothesis or visibility change.

## Continuation note

B50–B53 were finished by a fresh seat (Claude Opus 5.5, effort high, 2026-10-26) after the first
seat was cut off by a usage limit. At resume: ledger SHA-256 re-verified
(`8dff6d74…cae3d17a`), HEAD `3abe7784` (B49) as recorded in `PROGRESS.md`. The uncommitted B50 edit
left in the worktree was inspected, found sound (signatures byte-exact to the record), completed
(two proof repairs: a missing `Homeomorph.symm_apply_apply` rewrite and the named argument
`hg :=` of `IsLocalDiffeomorphAt.comp`) and committed as B50. B01–B49 were not touched.

## Returns and supplier waits

- None open. N33 / B33 was returned to Stage 5 (`∀ t` elaborated with `t : ℕ`), amended and re-frozen
  (`52e52ef0…`), and committed as `00ce7fa4`.
- No supplier waits (no incoming frozen supplier lane).

## Standard checks (final head `ddf31a9a`)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1 Lib.AxiomAudit` →
  `Build completed successfully (9947 jobs).`; audit `#print axioms` lines in the log:
  6555 × `[propext, Classical.choice, Quot.sound]`, 179 × `[propext, Quot.sound]`, 44 × `[propext]`,
  2 × `[Quot.sound]`, 35 × no axioms, 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9661 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps (`.lean` files): `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/` importing
  Hopf/Center: none; `Center/` importing Hopf: none; `Unused` imported only inside `Unused/` and by
  `Unused.lean`; no `sorry`/`axiom`/`opaque`/`native_decide` in the `.lean` files changed since
  `f396d684`; the changed FREE files name no project constant; `git diff --check f396d684 HEAD` → no
  output.

## Native-only closure

- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Shared.Proof.LCP`
  → `closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP`;
  with prefix `Hopf` → `… 103200 constants, 0 from modules with prefix Hopf`.
- main CHARGED outputs, module `Center.Native.Algebra.MappingTorusTranslations`:
  `native_gluing_comparison` → `39490 constants, 0 from modules with prefix Shared.Proof.LCP`, and
  `0 from modules with prefix Hopf`; `native_smooth_gluing_of_extension` → `39934 constants, 0` /
  `0`.

## Standard checks after B33 (head `8637eab8`, 2026-10-26)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1 Lib.AxiomAudit` →
  `Build completed successfully (9947 jobs).`; the audit prints 6817 entries (6782 `depends on axioms`
  + 35 `does not depend on any axioms`) = the 6815 before B33 + the two new probes; 0 `sorryAx`.
  (Corrected 2026-10-26, review finding F-C: this line first read "4883 × `[propext,
  Classical.choice, Quot.sound]`, 170 × `[propext, Quot.sound]`, …", which counted only the entries
  printed on one line; 1683 further full-triple entries are printed wrapped over three lines
  (`[propext,` / `Classical.choice,` / `Quot.sound]`) because their constant names are long, so
  4883 + 1683 = 6566 full-triple entries.  Nothing was dropped from the audit.)  The two new probes
  `EquivariantAffine.interpolate`, `EquivariantAffine.smooth_interpolation` →
  `[propext, Classical.choice, Quot.sound]`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9661 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/` importing Hopf/Center:
  none; `Center/` importing Hopf: none; `Unused` imported only inside `Unused/` and by `Unused.lean`;
  no `sorry`/`axiom`/`opaque`/`native_decide` in the `.lean` files changed since `f396d684` (one hit,
  the word "axiom" in a comment of `Lib/AxiomAudit.lean`); `git diff --check f396d684 HEAD` → no output.
- closure: `Center.Native.mathoverflow_1973_of_native` → `103200 constants, 0 from modules with prefix
  Shared.Proof.LCP` and `0 from modules with prefix Hopf`;
  `Center.Native.Algebra.MappingTorusTranslations.native_gluing_comparison` → `39490 constants, 0` / `0`;
  `native_smooth_gluing_of_extension` → `39934 constants, 0` / `0`.

## For the owner

- `Collar.open_end_extension` and `MappingTorus.LatticeModel.Data.joint_end_correction` carry a
  `[T2Space O]` hypothesis their proofs do not use, while the open center is Hausdorff only under
  `OpenCenterHypotheses`. N53 therefore applies the end correction on the end
  `A_{M₀,c₀} × (0, 1)` itself and extends its time-one map by `Collar.extendHomeomorph`; no
  hypothesis was added to N53. Dropping the unused `T2Space` from the two FREE statements would let
  consumers apply them to `X°` directly.
- `native_smooth_gluing_of_extension` does not use `heq` (the agreement `hagree` and the smooth
  data carry everything); the recorded signature keeps it.
