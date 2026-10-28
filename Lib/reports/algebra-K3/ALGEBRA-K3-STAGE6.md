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
  (`[propext,` / `Classical.choice,` / `Quot.sound]`) because their constant names are long.  Parsed
  across wrapped lines the 6782 entries are 6557 × `[propext, Classical.choice, Quot.sound]`, 179 ×
  `[propext, Quot.sound]`, 44 × `[propext]`, 2 × `[Quot.sound]`.  Nothing was dropped from the audit.)  The two new probes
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

## Review fixes 2026-10-26

Review: `/home/goblin/s6-notes/review/stage6-algebra-K3-FABLE-REVIEW.md` (MERGEABLE WITH FIXES).
Ledger re-verified unchanged (SHA-256 `52e52ef0…cc45f138`); the 270 recorded outputs keep name,
statement, destination file and visibility (checks below). One commit per item.

| item | finding | commit | result |
|---|---|---|---|
| 1 | 3 (F-H) dead public helpers | `e0c7308a` | six helpers moved verbatim to `Unused/Topology/MappingTorus/` |
| 2 | 5 (F-G/F-M) dead imports | `7b37aa0f` | `import …AffineQuotient` (TranslationDefect) and `import …SquareZeroWinding` (AffineUntwisting) dropped; Lib, Center, Unused build |
| 3 | 8 (F-N) duplicate | `3f2f5b73` | `Glue.emptyGlueHomeomorph` (recorded, N26) keeps its statement; body is now `(ComplexManifold.emptyGlueHomeomorph (e := f) (f := i)).symm` under `letI : TopologicalSpace B := ⊥` (the original carries a `[TopologicalSpace A]` its type does not involve); `emptyGlueHomeomorph_apply` still `rfl` |
| 4 | 2 (F-B) FREE engine in the CHARGED file | `83444151` | nine declarations moved verbatim (`private` dropped, docstrings added) to `Glue` in the two FREE gluing files; N53 consumes them from there; the FREE files import nothing new |
| 5 | 6 (F-D) unrecorded public surface | `3766e05d` | 39 file-internal helpers `private`; `Collar.extendHomeomorph_symm_apply` (used nowhere) to `Unused/`; 62 unrecorded helpers stay public (table below) |
| 6 | 7 (F-I) ℝ re-proofs | `1a24ba28` | four `Quotient.lean` lemmas stated over `𝕜`; four private copies in `LatticeLifting.lean` deleted; `quotientCovering_smooth` kept (not a drop-in, see below) |
| 7 | 11 code parts | `4f0db712` | `torusCongr`, `torusCongr_mk` → `MappingTorus.torusCongr`, `MappingTorus.torusCongr_mk` (same file) |
| 8 | 10 (F-C) receipt arithmetic | `ee6d6e32` | post-B33 audit line corrected in place |
| 9 | — | this commit | this section; `PROGRESS.md` complete |

Not in scope (owner/ledger decisions pending, per the brief): §6 simplifications, finding 1 (vestigial
`[T2Space O]`), finding 4 (`familyCutoff` vs `cutoff`), the ledger parts of finding 11.

### Moves to `Unused/` (verbatim, registered in `Unused.lean`)

| declaration | from | to |
|---|---|---|
| `MappingTorus.LatticeModel.Data.projection_apply` | `Lib/Topology/MappingTorus/LatticeModelManifold.lean` | `Unused/Topology/MappingTorus/LatticeModelManifold.lean` |
| `MappingTorus.LatticeModel.Data.monodromy_zpow_add` | same | same |
| `MappingTorus.LatticeModel.Data.torusHomeomorph_point` | same | same |
| `MappingTorus.LatticeModel.Data.translateMap_point` | `Lib/Topology/MappingTorus/TranslationDefect.lean` | `Unused/Topology/MappingTorus/TranslationDefect.lean` |
| `MappingTorus.LatticeModel.Data.descend_point` | same | same |
| `MappingTorus.LatticeModel.Data.scaledSection_neg` | `Lib/Topology/MappingTorus/TranslationCollar.lean` | `Unused/Topology/MappingTorus/TranslationCollar.lean` |
| `Collar.extendHomeomorph_symm_apply` | `Lib/Topology/Collar/Extension.lean` | `Unused/Topology/Collar/Extension.lean` |

### Moves from the CHARGED file to `Lib` (verbatim; `private` → public)

| old (private, `Center/Native/Algebra/MappingTorusTranslations.lean`) | new |
|---|---|
| `capMap`, `capMap_apply`, `capMap_of_not_mem`, `capMap_of_mem`, `continuous_capMap`, `compareAlong`, `compareAlong_inr` | `Glue.*` in `Lib/Topology/Gluing/OpenEmbedding.lean` (new subsection "Comparing two gluings along an open embedding") |
| `pushed_homeomorph_smooth`, `contMDiff_capMap` | `Glue.*` in `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean` |

### Deletions (replaced by the landed original)

| deleted (private, branch-only) | replaced by |
|---|---|
| `MappingTorus.LatticeModel.Data.contDiffOn_of_sub_mem` (`LatticeLifting.lean`) | `contDiffOn_of_sub_mem_discrete` (`Lib/Topology/Covering/Quotient.lean`, now over `𝕜`) |
| `…Data.isManifold_fibre` | instance `DiscreteQuotient.isManifold` (now over `𝕜`) |
| `…Data.contMDiff_mkQ` | `DiscreteQuotient.contMDiff_mkQ` (now over `𝕜`) |
| `…Data.contMDiffAt_of_comp_mkQ` | `DiscreteQuotient.contMDiffAt_of_comp_mkQ` (new in `Quotient.lean`: the pointwise form of the generalised `DiscreteQuotient.contMDiff_of_comp_mkQ`, which is now its corollary) |

`contMDiffOn_localInverse` stays private in `LatticeLifting.lean` (no landed counterpart for the
`DiscreteQuotient` charts; `CoveringQuotient.localInverse_holomorphic` is about other charts).
`LatticeModelManifold.lean`'s private `quotientCovering_smooth` is kept: it proves the smooth
structure for the recorded `totalChartedSpace`, whose recorded body is
`IsLocalHomeomorph.chartedSpace` (charts through a right inverse of the projection), while the
landed `CoveringQuotient.isManifold`/`contMDiff_project`/`project_isLocalDiffeomorph` are about
`CoveringQuotient.chartedSpace` (charts through `CoveringQuotient.representative`), so replacing
it needs a ledger amendment of the `totalChartedSpace` body (review §6 rank 4); it already uses the
`𝕜`-general `CoveringQuotient.contMDiffOn_lift`. The ℂ consumers of the four generalised lemmas
(`Lib/Geometry/Complex/TorusFamily.lean`, `…/Examples/NontrivialTorsor.lean`,
`Hopf/Proof/LCP/LocalModels.lean`, `Unused/Geometry/Complex/*`) build unchanged.

### Renames (unrecorded, every consumer updated)

`MappingTorus.LatticeModel.Data.torusCongr` → `MappingTorus.torusCongr`,
`MappingTorus.LatticeModel.Data.torusCongr_mk` → `MappingTorus.torusCongr_mk`
(`Lib/Topology/MappingTorus/Convention.lean`; consumers in the same file resolve through the
enclosing namespace).

### Made private (39, file-internal, consumed by no other file)

`LatticeModel.lean`: `map_monodromy_lattice`. `LatticeModelManifold.lean`: `affineLift_apply`,
`affineLift_symm_apply`, `monodromy_symm_mem`, `monodromy_zpow_mem`, `affineLift_zpow_add`,
`mkQ_affineLift_zpow`, `deckPerm`, `deckPerm_apply`, `deckPerm_mem`, `deckGroup_smooth`.
`TranslationDefect.lean`: `affine_add`, `affine_zpow_add`, `point_injective`, `translate_respects`,
`isOpenQuotientMap_point`, `contMDiff_of_comp_projection`, `isOpenEmbedding_point_Ioo`,
`ordConnected_spaces`, `interpolate_covariant`, `descend_zpow`, `Intertwiner.latticeMap_integral`,
`Intertwiner.map_image`, `Intertwiner.fibreMap_monodromy`. `Convention.lean`: `affine_zero_symm`,
`affine_zero_symm_winding`, `inverse_fibreMonodromy`. `TranslationCollar.lean`:
`scaledSection_apply`. `Collar/Extension.lean`: `continuous_extendMap`. Manifold gluing file:
`chartAt_inl_eq`, `chartAt_inr_eq_of_not_mem`, `chartAt_inr_eq_of_mem`,
`contMDiffAt_openEmbedding_symm`, `gluingCharts_left`, `gluingCharts_right`.
`Equivariant/AffineSections.lean`: `EquivariantAffine.affine_mul`; manifold one:
`EquivariantAffine.smul_mem_saturation`. `TranslationCocycles.lean`:
`EquivariantTranslation.Data.map_lattice`, `cocycle_class_eq`.
(Kept public although the review listed them as "could be private": `translateMap`,
`scaledSection`, `projection`, `monodromy_zpow_linear`, `torusHomeomorph` — the `Unused/` files use
them; `shrinkCap*`, `affineLift_zpow_contDiff` — used by another file; `deckGroup` — it occurs in
the statement of `projection_isQuotientCoveringMap`; `familyScaled`, `familyCutoff*` — finding 4
ledger registration pending; `torusCongr*` — item 7.)

### Unrecorded public helpers (for the next ledger amendment)

Name, file, consumer files (`T/` = `Lib/Topology/`, `GM/` = `Lib/Geometry/Manifold/`,
`CNA/` = `Center/Native/Algebra/`, `U/` = `Unused/Topology/`; "in-file" = later declarations of the
same file) and the source signature; the file's `variable` context applies (`{E : Type u}
[NormedAddCommGroup E] [NormedSpace ℝ E]` in the `MappingTorus.LatticeModel.Data` files). Consumers by
textual search over the files changed since `f396d684`, hand-corrected for the homonyms
`exists_lift`/`exists_adjust`/`map_lattice` of `TranslationDefect` and `TranslationCocycles`.

`Lib/Topology/MappingTorus/LatticeModelManifold.lean`:

```lean
-- MappingTorus.LatticeModel.Data.affineLift — consumers: T/MappingTorus/TranslationDefect; in-file
def affineLift (D : Data E) (c : E) : E ≃ₜ E
-- MappingTorus.LatticeModel.Data.monodromy_mem — consumers: T/MappingTorus/Convention; in-file
theorem monodromy_mem (D : Data E) {v : E} (hv : v ∈ D.lattice) : D.monodromy v ∈ D.lattice
-- MappingTorus.LatticeModel.Data.monodromy_zpow_linear — consumers: U/MappingTorus/LatticeModelManifold; in-file
theorem monodromy_zpow_linear (D : Data E) (n : ℤ) :
    ∃ L : E →L[ℝ] E, ∀ x, (D.monodromy.toHomeomorph ^ n) x = L x
-- MappingTorus.LatticeModel.Data.affineLift_zpow_contDiff — consumers: T/MappingTorus/TranslationDefect; in-file
theorem affineLift_zpow_contDiff (D : Data E) (c : E) (n : ℤ) :
    ContDiff ℝ ∞ (D.affineLift c ^ n)
-- MappingTorus.LatticeModel.Data.point_eq_point_iff — consumers: CNA/MappingTorusTranslations, T/MappingTorus/TranslationDefect; in-file
theorem point_eq_point_iff (D : Data E) (c : E) (x y : D.Fibre) (s t : ℝ) :
    D.point c x s = D.point c y t ↔ ∃ n : ℤ, t = s + n ∧ y = (D.affine c ^ n) x
-- MappingTorus.LatticeModel.Data.projection — consumers: U/MappingTorus/LatticeModelManifold; in-file
def projection (D : Data E) (c : E) (p : E × ℝ) : D.Total c
-- MappingTorus.LatticeModel.Data.point_surjective — consumers: CNA/MappingTorusTranslations, T/MappingTorus/AffineUntwisting, T/MappingTorus/Convention, T/MappingTorus/TranslationCollar, T/MappingTorus/TranslationDefect; in-file
theorem point_surjective (D : Data E) (c : E) (z : D.Total c) : ∃ x s, D.point c x s = z
-- MappingTorus.LatticeModel.Data.continuous_point — consumers: CNA/MappingTorusTranslations, T/MappingTorus/TranslationDefect; in-file
theorem continuous_point (D : Data E) (c : E) :
    Continuous (fun p : D.Fibre × ℝ => D.point c p.1 p.2)
-- MappingTorus.LatticeModel.Data.isOpenMap_point — consumers: T/MappingTorus/TranslationDefect; in-file
theorem isOpenMap_point (D : Data E) (c : E) :
    IsOpenMap (fun p : D.Fibre × ℝ => D.point c p.1 p.2)
-- MappingTorus.LatticeModel.Data.deckGroup — consumers: in-file
def deckGroup (D : Data E) (c : E) : Subgroup (Equiv.Perm (E × ℝ))
-- MappingTorus.LatticeModel.Data.projection_isQuotientCoveringMap — consumers: in-file
theorem projection_isQuotientCoveringMap (D : Data E) (c : E) [DiscreteTopology D.lattice] :
    IsQuotientCoveringMap (D.projection c) (D.deckGroup c)
-- MappingTorus.LatticeModel.Data.torusHomeomorph — consumers: T/MappingTorus/Convention, U/MappingTorus/LatticeModelManifold; in-file
def torusHomeomorph (D : Data E) (c : E) :
    D.Total c ≃ₜ _root_.MappingTorus.Torus (D.affine c).symm
-- MappingTorus.LatticeModel.Data.torusHomeomorph_base — consumers: T/MappingTorus/Convention; in-file
theorem torusHomeomorph_base (D : Data E) (c : E) (z : D.Total c) :
    _root_.MappingTorus.base (D.affine c).symm (D.torusHomeomorph c z) = D.base c z
```

`Lib/Topology/MappingTorus/TranslationDefect.lean`:

```lean
-- MappingTorus.LatticeModel.Data.section_zpow — consumers: T/MappingTorus/Convention; in-file
theorem section_zpow (D : Data E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) (s : ℝ) (n : ℤ) :
    f (s + n) = (D.fibreMonodromy.toHomeomorph ^ n) (f s)
-- MappingTorus.LatticeModel.Data.translateMap — consumers: U/MappingTorus/TranslationDefect; in-file
def translateMap (D : Data E) (c : E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) : C(D.Total c, D.Total c)
-- MappingTorus.LatticeModel.Data.exists_smooth_local_lift — consumers: CNA/MappingTorusTranslations; in-file
theorem exists_smooth_local_lift (D : Data E) [DiscreteTopology D.lattice]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ F H) {f : M → D.Fibre} {y : M}
    (hf : ContMDiffAt I (𝓘(ℝ, E)) ∞ f y) :
    ∃ g : M → E, ContMDiffAt I (𝓘(ℝ, E)) ∞ g y ∧ ∀ᶠ y' in 𝓝 y, D.lattice.mkQ (g y') = f y'
-- MappingTorus.LatticeModel.Data.exists_lift — consumers: T/MappingTorus/Convention; in-file
theorem exists_lift (D : Data E) [DiscreteTopology D.lattice] (f : D.Section) :
    ∃ b : C(ℝ, E), ∀ s, D.lattice.mkQ (b s) = f.1 s
-- MappingTorus.LatticeModel.Data.exists_adjust — consumers: in-file
theorem exists_adjust (D : Data E) [DiscreteTopology D.lattice] {f g : D.Section}
    (heq : D.defect f = D.defect g) {bf bg : C(ℝ, E)} (hbf : ∀ s, D.lattice.mkQ (bf s) = f.1 s)
    (hbg : ∀ s, D.lattice.mkQ (bg s) = g.1 s) {df dg : D.lattice}
    (hdf : ∀ s, bf (s + 1) - D.monodromy (bf s) = df)
    (hdg : ∀ s, bg (s + 1) - D.monodromy (bg s) = dg) :
    ∃ l : D.lattice, ∀ s, (bg (s + 1) + l) - D.monodromy (bg s + l) = df
-- MappingTorus.LatticeModel.Data.descend — consumers: T/MappingTorus/AffineUntwisting, U/MappingTorus/TranslationDefect; in-file
def descend {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : Data E)
    (D' : Data E') (c : E) (c' : E') (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre)
    (hΦ : Continuous fun p : D.Fibre × ℝ => Φ p.2 p.1)
    (hΦ' : Continuous fun p : D'.Fibre × ℝ => (Φ p.2).symm p.1)
    (hcomm : ∀ s x, Φ (s + 1) (D.affine c x) = D'.affine c' (Φ s x)) :
    D.Total c ≃ₜ D'.Total c'
-- MappingTorus.LatticeModel.Data.Intertwiner.map_lattice — consumers: in-file
theorem map_lattice (L : Intertwiner D D') :
    D.lattice.map ((L.realMap.toLinearEquiv.restrictScalars ℤ : E ≃ₗ[ℤ] E') : E →ₗ[ℤ] E') =
      D'.lattice
```

`Lib/Topology/MappingTorus/Convention.lean`:

```lean
-- MappingTorus.torusCongr — consumers: in-file
def torusCongr {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X} (h : f = g) :
    _root_.MappingTorus.Torus f ≃ₜ _root_.MappingTorus.Torus g
-- MappingTorus.torusCongr_mk — consumers: in-file
theorem torusCongr_mk {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X} (h : f = g) (p : ℝ × X) :
    torusCongr h (_root_.MappingTorus.mk f p) = _root_.MappingTorus.mk g p
```

`Lib/Topology/MappingTorus/AffineUntwisting.lean`:

```lean
-- MappingTorus.LatticeModel.Data.monodromy_nilpotent — consumers: T/MappingTorus/Convention; in-file
theorem monodromy_nilpotent (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    M (M v - v) = M v - v
-- MappingTorus.LatticeModel.Data.contMDiff_total_of_comp — consumers: in-file
theorem contMDiff_total_of_comp (D : Data E) (c : E) [DiscreteTopology D.lattice]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (J : ModelWithCorners ℝ F' H') (g : D.Total c → N)
    (hg : ContMDiff (𝓘(ℝ, E × ℝ)) J ∞ (fun p : E × ℝ => g (D.point c (D.lattice.mkQ p.1) p.2))) :
    ContMDiff (𝓘(ℝ, E × ℝ)) J ∞ g
-- MappingTorus.LatticeModel.Data.untwist_smooth — consumers: in-file
theorem untwist_smooth (D : Data E) [DiscreteTopology D.lattice] (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) (hks : ContDiff ℝ ∞ k) :
    ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk) ∧
      ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk).symm
```

`Lib/Topology/MappingTorus/TranslationCollar.lean`:

```lean
-- MappingTorus.LatticeModel.Data.scaledSection — consumers: U/MappingTorus/TranslationCollar; in-file
def scaledSection (D : Data E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    (μ : ℝ) : D.Section
-- MappingTorus.LatticeModel.Data.familyScaled — consumers: in-file
def familyScaled (D : Data E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (μ : ℝ) (r : J) : D.Section
-- MappingTorus.LatticeModel.Data.familyCutoff — consumers: in-file
def familyCutoff (D : Data E) (c : E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) (t : ℝ) :
    D.Total c × J ≃ₜ D.Total c × J
-- MappingTorus.LatticeModel.Data.familyCutoff_mk — consumers: in-file
theorem familyCutoff_mk (D : Data E) (c : E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) (t : ℝ) (x : D.Fibre)
    (s : ℝ) (r : J) :
    D.familyCutoff c v hv χ t (D.point c x s, r) =
      (D.point c (x + D.lattice.mkQ ((t * χ r) • v (s, r))) s, r)
-- MappingTorus.LatticeModel.Data.familyCutoff_joint — consumers: in-file
theorem familyCutoff_joint (D : Data E) (c : E) {J : Type*} [TopologicalSpace J]
    (v : C(ℝ × J, E)) (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) :
    Continuous (fun z : ℝ × (D.Total c × J) => D.familyCutoff c v hv χ z.1 z.2) ∧
      Continuous (fun z : ℝ × (D.Total c × J) => (D.familyCutoff c v hv χ z.1).symm z.2) ∧
      D.familyCutoff c v hv χ 0 = Homeomorph.refl _
```

`Lib/Topology/Collar/Extension.lean`:

```lean
-- Collar.extendMap — consumers: GM/Collar/Extension, U/Collar/Extension; in-file
def extendMap (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (y : Y) : Y
-- Collar.extendMap_apply — consumers: CNA/MappingTorusTranslations, GM/Collar/Extension; in-file
theorem extendMap_apply (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (x : X) :
    extendMap i hi φ (i x) = i (φ x)
-- Collar.extendMap_of_not_mem — consumers: GM/Collar/Extension; in-file
theorem extendMap_of_not_mem (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) {y : Y}
    (hy : y ∉ Set.range i) : extendMap i hi φ y = y
-- Collar.extendMap_of_not_mem_image — consumers: GM/Collar/Extension; in-file
theorem extendMap_of_not_mem_image (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (C : Set X)
    (hφ : ∀ x, x ∉ C → φ x = x) {y : Y} (hy : y ∉ i '' C) : extendMap i hi φ y = y
-- Collar.extendHomeomorph — consumers: CNA/MappingTorusTranslations, GM/Collar/Extension, U/Collar/Extension; in-file
def extendHomeomorph (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X) (hC : IsClosed (i '' C))
    (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) : Y ≃ₜ Y
-- Collar.extendHomeomorph_apply — consumers: in-file
theorem extendHomeomorph_apply (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X)
    (hC : IsClosed (i '' C)) (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) (y : Y) :
    extendHomeomorph i hi C hC φ hs y = extendMap i hi φ y
-- Collar.symm_apply_of_not_mem — consumers: GM/Collar/Extension; in-file
theorem symm_apply_of_not_mem {C : Set X} (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) :
    ∀ x, x ∉ C → φ.symm x = x
-- Collar.extend_family — consumers: in-file
theorem extend_family (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X) (hC : IsClosed (i '' C))
    (φ : T → X ≃ₜ X) (hφ : Continuous fun z : T × X => φ z.1 z.2)
    (hφ' : Continuous fun z : T × X => (φ z.1).symm z.2) (hs : ∀ t x, x ∉ C → φ t x = x) :
    ∃ ψ : T → Y ≃ₜ Y, Continuous (fun z : T × Y => ψ z.1 z.2) ∧
      Continuous (fun z : T × Y => (ψ z.1).symm z.2) ∧ (∀ t x, ψ t (i x) = i (φ t x)) ∧
      ∀ t y, y ∉ i '' C → ψ t y = y
```

`Lib/Topology/Gluing/OpenEmbedding.lean`:

```lean
-- Glue.shrinkCap — consumers: GM/Gluing/OpenEmbedding; in-file
def shrinkCap {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (c : C) :
    _root_.Glue (fun z : {y : B // (y : C) ∈ C'} => f z.1)
      (fun z : {y : B // (y : C) ∈ C'} => (⟨z.1.1, z.2⟩ : C'))
-- Glue.shrinkCap_of_mem — consumers: GM/Gluing/OpenEmbedding; in-file
theorem shrinkCap_of_mem {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (c : C') : shrinkCap B C' hcover f c = inr _ _ c
-- Glue.shrinkCap_val — consumers: GM/Gluing/OpenEmbedding; in-file
theorem shrinkCap_val {C : Type u} {O : Type v} (B C' : Set C) (hcover : C' ∪ B = Set.univ)
    (f : B → O) (b : B) : shrinkCap B C' hcover f b = inl _ _ (f b)
-- Glue.capMap — consumers: GM/Gluing/OpenEmbedding; in-file
def capMap {A O C : Type*} (e₀ e₁ : A → O) (i : A → C) (K : O → O) (c : C) :
    _root_.Glue e₁ i
-- Glue.capMap_apply — consumers: GM/Gluing/OpenEmbedding; in-file
theorem capMap_apply {A O C : Type*} (e₀ e₁ : A → O) (i : A → C)
    (hi : Function.Injective i) (K : O → O) (z : A) :
    capMap e₀ e₁ i K (i z) = _root_.Glue.inl e₁ i (K (e₀ z))
-- Glue.capMap_of_not_mem — consumers: in-file
theorem capMap_of_not_mem {A O C : Type*} (e₀ e₁ : A → O) (i : A → C) (K : O → O)
    {c : C} (hc : c ∉ Set.range i) : capMap e₀ e₁ i K c = _root_.Glue.inr e₁ i c
-- Glue.capMap_of_mem — consumers: GM/Gluing/OpenEmbedding; in-file
theorem capMap_of_mem {A O C : Type*} (e₀ e₁ : A → O) (i : A → C)
    (hi : Function.Injective i) (K : O → O) (C' : Set C)
    (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) {c : C} (hc : c ∈ C') :
    capMap e₀ e₁ i K c = _root_.Glue.inr e₁ i c
-- Glue.continuous_capMap — consumers: in-file
theorem continuous_capMap {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e₀ e₁ : A → O) (he₀ : Continuous e₀) (i : A → C)
    (hi : IsOpenEmbedding i) (K : O ≃ₜ O) (C' : Set C) (hC' : IsOpen C')
    (hcover : C' ∪ Set.range i = Set.univ) (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) :
    Continuous (capMap e₀ e₁ i K)
-- Glue.compareAlong — consumers: CNA/MappingTorusTranslations; in-file
def compareAlong {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e₀ e₁ : A → O) (he₀ : Continuous e₀) (he₁ : Continuous e₁) (i : A → C)
    (hi : IsOpenEmbedding i) (C' : Set C) (hC' : IsOpen C')
    (hcover : C' ∪ Set.range i = Set.univ) (K : O ≃ₜ O) (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) :
    _root_.Glue e₀ i ≃ₜ _root_.Glue e₁ i
-- Glue.compareAlong_inr — consumers: CNA/MappingTorusTranslations
theorem compareAlong_inr {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e₀ e₁ : A → O) (he₀ : Continuous e₀) (he₁ : Continuous e₁) (i : A → C)
    (hi : IsOpenEmbedding i) (C' : Set C) (hC' : IsOpen C')
    (hcover : C' ∪ Set.range i = Set.univ) (K : O ≃ₜ O) (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z))
    {c : C} (hc : c ∈ C') :
    compareAlong e₀ e₁ he₀ he₁ i hi C' hC' hcover K h (_root_.Glue.inr e₀ i c) =
      _root_.Glue.inr e₁ i c
```

`Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`:

```lean
-- Glue.isLocalDiffeomorph_of_openEmbedding — consumers: in-file
theorem isLocalDiffeomorph_of_openEmbedding [Nonempty M] (φ : M → N) (hφ : IsOpenEmbedding φ)
    (h1 : ∀ x, ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (φ x) ∘ φ) x)
    (h2 : ∀ x, ContMDiffAt I 𝓘(ℝ, E) ∞
      (extChartAt I x ∘ (hφ.toOpenPartialHomeomorph φ).symm) (φ x)) :
    IsLocalDiffeomorph I I ∞ φ
-- Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq — consumers: in-file
theorem contMDiffAt_extChartAt_comp_of_eventuallyEq {g : M → N} {x : M}
    (h : extChartAt I (g x) ∘ g =ᶠ[𝓝 x] extChartAt I x) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (g x) ∘ g) x
-- Glue.homeomorph_chartAt_eventuallyEq — consumers: in-file
theorem homeomorph_chartAt_eventuallyEq {H M N : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace H M] (g : M ≃ₜ N) (z : N) :
    letI
-- Glue.pushed_homeomorph_smooth — consumers: CNA/MappingTorusTranslations
theorem pushed_homeomorph_smooth {F H M N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] (g : M ≃ₜ N) :
    letI
-- Glue.contMDiff_capMap — consumers: CNA/MappingTorusTranslations
theorem contMDiff_capMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O] [TopologicalSpace C]
    [ChartedSpace H A] [ChartedSpace H O] [ChartedSpace H C]
    (e₀ e₁ : A → O) (he₀ : ContMDiff I I ∞ e₀) (i : A → C) (hi : IsOpenEmbedding i)
    (his : IsLocalDiffeomorph I I ∞ i) (K : O ≃ₜ O) (hK : ContMDiff I I ∞ K) (C' : Set C)
    (hC' : IsOpen C') (hcover : C' ∪ Set.range i = Set.univ)
    (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) [ChartedSpace H (_root_.Glue e₁ i)]
    (hl : IsLocalDiffeomorph I I ∞ (_root_.Glue.inl e₁ i))
    (hr : IsLocalDiffeomorph I I ∞ (_root_.Glue.inr e₁ i)) :
    ContMDiff I I ∞ (capMap e₀ e₁ i K)
```

`Lib/Topology/Equivariant/TranslationCocycles.lean`:

```lean
-- EquivariantTranslation.Data.toLatticeData — consumers: in-file
def toLatticeData (D : Data E G) : MappingTorus.LatticeModel.Data E
-- EquivariantTranslation.Data.exists_lift — consumers: in-file
theorem exists_lift (D : Data E G) [DiscreteTopology D.lattice] [SimplyConnectedSpace U]
    [LocallyPathConnectedSpace U] (f : D.sections U) :
    ∃ b : C(U, E), ∀ x, D.lattice.mkQ (b x) = f.1 x
-- EquivariantTranslation.Data.cocycle_real — consumers: in-file
theorem cocycle_real (D : Data E G) (d : D.cocycles) (g h : G) :
    ((d.1 (g * h) : D.lattice) : E) = (d.1 g : E) + D.realAction g (d.1 h : E)
-- EquivariantTranslation.Data.sectionOf — consumers: in-file
def sectionOf (D : Data E G) (d : D.cocycles) (h : C(U, E))
    (hh : ∀ g x, h (g • x) = D.realAction g (h x) + (d.1 g : E)) : D.sections U
-- EquivariantTranslation.Data.exists_adjust — consumers: in-file
theorem exists_adjust (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] {f g : D.sections U}
    (heq : D.defectHom f = D.defectHom g) {bf bg : C(U, E)}
    (hbf : ∀ x, D.lattice.mkQ (bf x) = f.1 x) (hbg : ∀ x, D.lattice.mkQ (bg x) = g.1 x)
    {df dg : D.cocycles} (hdf : ∀ a x, bf (a • x) - D.realAction a (bf x) = (df.1 a : E))
    (hdg : ∀ a x, bg (a • x) - D.realAction a (bg x) = (dg.1 a : E)) :
    ∃ l : D.lattice, ∀ a x, (bg (a • x) + l) - D.realAction a (bg x + l) = (df.1 a : E)
-- EquivariantTranslation.Data.interpolate_equivariant — consumers: in-file
theorem interpolate_equivariant (D : Data E G) (b b' : U → E) (d : D.cocycles)
    (hb : ∀ a x, b (a • x) - D.realAction a (b x) = (d.1 a : E))
    (hb' : ∀ a x, b' (a • x) - D.realAction a (b' x) = (d.1 a : E)) (t : ℝ) (a : G) (x : U) :
    D.lattice.mkQ ((1 - t) • b (a • x) + t • b' (a • x)) =
      D.fibreAction a (D.lattice.mkQ ((1 - t) • b x + t • b' x))
```

`Lib/Geometry/Manifold/Equivariant/AffineSections.lean`:

```lean
-- EquivariantAffine.isOpen_saturation — consumers: in-file
theorem isOpen_saturation [ContinuousConstSMul G U] {V : Set U} (hV : IsOpen V) :
    IsOpen (saturation (G
-- EquivariantAffine.locallyFinite_translates — consumers: in-file
theorem locallyFinite_translates [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G U]
    [ProperSMul G U] [WeaklyLocallyCompactSpace U] {T : Set U} (hT : IsCompact T) :
    LocallyFinite fun g : G => (fun y => g • y) '' T
-- EquivariantAffine.invariant_bump — consumers: in-file
theorem invariant_bump (hG : ∀ g : G, ContMDiff I I ∞ (fun x : U => g • x)) (x : U)
    [Finite (MulAction.stabilizer G x)] (P : Set U) (hPo : IsOpen P)
    (hPstab : ∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' P = P)
    (hPdis : ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' P) P)
    (C L : Set U) (hC : IsCompact C) (hL : IsCompact L) (hCL : C ⊆ interior L) (hLP : L ⊆ P) :
    ∃ b : U → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ z, 0 ≤ b z) ∧ (∀ (g : G) z, b (g • z) = b z) ∧
      tsupport b ⊆ saturation (G
```

### For the ledger

- **K5 N49 / N28–N29 (finding 2).** Quote `Glue.compareAlong` (open-embedding form) instead of the
  subtype-form `compareShrunk` family; `Lib/Topology/Gluing/OpenEmbedding.lean`, namespace `Glue`,
  public:
  ```lean
  def compareAlong {A O C : Type*} [TopologicalSpace A] [TopologicalSpace O]
      [TopologicalSpace C] (e₀ e₁ : A → O) (he₀ : Continuous e₀) (he₁ : Continuous e₁) (i : A → C)
      (hi : IsOpenEmbedding i) (C' : Set C) (hC' : IsOpen C')
      (hcover : C' ∪ Set.range i = Set.univ) (K : O ≃ₜ O) (h : ∀ z, i z ∈ C' → e₁ z = K (e₀ z)) :
      _root_.Glue e₀ i ≃ₜ _root_.Glue e₁ i
  theorem compareAlong_inr … {c : C} (hc : c ∈ C') :
      compareAlong e₀ e₁ he₀ he₁ i hi C' hC' hcover K h (_root_.Glue.inr e₀ i c) =
        _root_.Glue.inr e₁ i c
  ```
  (on `inl` it is `inl ∘ K` by `rfl`); smooth version through `Glue.smooth_of_piecewise` (N26) and
  `Glue.contMDiff_capMap` (`Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`). Elaborated:
  `@Glue.compareAlong : {A : Type u_1} → {O : Type u_2} → {C : Type u_3} → [TopologicalSpace A] →
  [TopologicalSpace O] → [TopologicalSpace C] → (e₀ e₁ : A → O) → Continuous e₀ → Continuous e₁ →
  (i : A → C) → IsOpenEmbedding i → (C' : Set C) → IsOpen C' → C' ∪ Set.range i = Set.univ →
  (K : O ≃ₜ O) → (∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) → Glue e₀ i ≃ₜ Glue e₁ i`.
  With that amendment `shrinkCap*`, `shrinkHomeomorph*`, `compareShrunk*`, `inner_agreement`,
  `shrink_smooth`, `compareShrunk_smooth` lose their only prospective consumer (review §4.2).
- **Finding 1 (F-A).** N23–N25: drop `[T2Space O]` from `Collar.open_end_extension`,
  `joint_end_correction`, `smooth_joint_end_correction` (and the other vestigial binders the review
  lists: `hd hda hr`, `[CompactSpace A] [TopologicalSpace S] [T2Space O]` on `end_family_extension`,
  `hb hr` on `boundary_extension`, `hb` on the smooth correction); no proof changes; textbook
  P018/P019 "Hausdorff".
- **Finding 4 (F-K).** N22/N24: `joint_end_correction` consumes `familyScaled`, `familyCutoff`,
  `familyCutoff_mk`, `familyCutoff_joint` (`TranslationCollar.lean`, public, signatures in the table
  above), not the six N22 outputs; register them (P018's cutoff with `v(s, r)`), with `cutoff` its
  constant-in-`r` case.
- **Finding 5 (F-G/F-M).** `imports.production` of N06–N15 (`TranslationDefect.lean`): drop
  `import Lib.Topology.MappingTorus.AffineQuotient`; of N16–N21 (`AffineUntwisting.lean`): drop
  `import Lib.Topology.MappingTorus.SquareZeroWinding` (both removed in the tree, `7b37aa0f`).
  `dependencies.HEAD` names no proof uses: N02 `CoveringQuotient.isManifold`,
  `CoveringQuotient.contMDiff_project`, `CoveringQuotient.contMDiff_of_comp` (N02 now uses
  `contDiffOn_of_sub_mem_discrete`, `DiscreteQuotient.isManifold`, `DiscreteQuotient.contMDiff_mkQ`,
  `DiscreteQuotient.contMDiffAt_of_comp_mkQ`; `DiscreteQuotient.chartedSpace` is used as an
  instance); N06 `MappingTorus.mk_eq_mk_iff`, `MappingTorus.TranslationCocycle.cylinder_deck`,
  `MappingTorus.TranslationCocycle.shear`; N10 `exists_contMDiffMap_zero_one_nhds_of_isClosed`; N14
  `MappingTorus.conjugate`, `MappingTorus.conjugate_mk`; N15
  `MappingTorus.TranslationCocycle.shear_add_apply`; N16 `Module.End.oneAddSMulEquiv`; N17
  `Module.End.oneAddSMul_mul_oneAddSMul`,
  `MappingTorus.SquareZeroWinding.Data.windingLift_add_int_sub_linearEquiv_neg`; N18
  `MappingTorus.SquareZeroWinding.Data.windingShift_add_int`,
  `MappingTorus.SquareZeroWinding.Data.translationCocycle` (none of these names occurs in the
  destination file).
- **Finding 11, ledger parts.** N53's recorded prior outputs N27–N29 are not used (shape: the
  native cap is attached along the open embedding `D.collar`, not a subtype); it uses
  `Glue.compareAlong`, `Collar.extendHomeomorph`, `Collar.extendMap_apply` and N24 on
  `A_{M₀,c₀} × (0,1)`. `heq` of `native_smooth_gluing_of_extension` is unused (kept as recorded);
  `smooth_joint_end_correction` is never applied. N33 (`interpolate`, `smooth_interpolation`) has no
  consumer; N36/N38 inline the interpolation (`EquivariantTranslation.Data.interpolate_equivariant`,
  public; `interpolate_covariant`, now private). `@[instance_reducible]` sits on
  `totalChartedSpace` (N04), `nativeTotalChartedSpace` and `nativeChartedSpace` (N50), not in the
  records. The instance binders `[T2Space (orbitRel.Quotient G U)]` / `[ContinuousSMul G U]` of
  N35/N36/N38 are derivable from `[ProperSMul G U]` (Mathlib
  `t2Space_quotient_mulAction_of_properSMul`, `ProperSMul.toContinuousSMul`); frozen rows, left as
  recorded. N43's `conventionHomeomorph` is by definition `D.torusHomeomorph c`; record
  `torusHomeomorph`, `torusHomeomorph_base` under N04 (or let N44/N45/N49 quote them).
- **Glue.emptyGlueHomeomorph (N26).** Statement unchanged; body now the inverse of
  `ComplexManifold.emptyGlueHomeomorph` (the record gives no body).
- **`MappingTorus.torusCongr`, `MappingTorus.torusCongr_mk`** (renamed, unrecorded) and the
  consumed helpers of the table above are the candidates for new ledger lines.

### For the owner (review §6, no decision taken)

1. One subcap comparison (`Glue.compareAlong`, now in `Lib`) instead of shrink-then-compare
   (N27–N29): ~330 Lib lines to `Unused/`, needs ledger and K5 amendments.
2. A Bruhat cut-off function instead of slices + invariant partition (N31–N36): ≈ 750 → ≈ 300 lines,
   re-freeze of N31–N36 and of K4's `PreciseSlices` quotation.
3. Export the product-end isotopy and let consumers extend it (N24): removes the `[T2Space O]` wall
   at the root, ~10 new lines.
4. One chart convention for covering quotients (N02/N04): `totalChartedSpace :=
   CoveringQuotient.chartedSpace …`, net ≈ −130 lines (the discrete-quotient part of the ℂ→𝕜 generalisation is done by item 6;
   `CoveringQuotient.localInverse_holomorphic`/`project_isLocalDiffeomorph` are still stated over ℂ).
5. One joint-lift and one lift–adjust–interpolate lemma (N11–N13): net ≈ −100 lines, N33 becomes
   the shared lemma.
6. Retire `cutoff`, keep `familyCutoff` (N22): ~130 lines dead.
7. Hausdorffness of `A_{M,c}` from proper discontinuity (N04): size-neutral.

### Checks (head before this commit `ee6d6e32`)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1 Lib.AxiomAudit Unused` →
  `Build completed successfully (9977 jobs).`; the audit prints 6817 entries (6782 `depends on
  axioms` + 35 `does not depend on any axioms`), parsed across wrapped lines: 6557 ×
  `[propext, Classical.choice, Quot.sound]`, 179 × `[propext, Quot.sound]`, 44 × `[propext]`,
  2 × `[Quot.sound]`, 35 × none, 0 `sorryAx`.
- the 270 recorded outputs: every one has its audit line; 268 × `[propext, Classical.choice,
  Quot.sound]`, `Glue.reparam_forward` → `[Quot.sound]`, `EquivariantAffine.saturation` → none.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9661 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`. (`lake build Hopf` reports
  "Hopf: some modules have bad imports" for the frozen `Hopf` library glob, no `Hopf/` file is touched;
  `Hopf.Proof.LCP.LocalModels`, the `Hopf` consumer of the generalised `contMDiff_of_comp_mkQ`,
  builds: `Build completed successfully (9060 jobs).`)
- signature check (review tooling `extract.py`/`compare.py` re-run on this head): 339 declaration
  items of the 53 records, 2 mismatches, both the `variable` lines of N29's record (as in the review),
  0 declaration mismatches; `ctx.py` output identical to the one on `0bfc86c5` up to line numbers and
  ordering.
- closure: `Center.Native.mathoverflow_1973_of_native` → `103200 constants, 0 from modules with prefix
  Shared.Proof.LCP` / `0 … Hopf`; `native_gluing_comparison` → `39490 constants, 0` / `0` (unchanged:
  the moved declarations change module, not number); `native_smooth_gluing_of_extension` →
  `39934 constants, 0` / `0`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/` importing Hopf/Center:
  none; `Center/` importing Hopf: none; `Unused` imported only inside `Unused/` and by `Unused.lean`;
  no `sorry`/`axiom`/`opaque`/`native_decide` in the `.lean` files changed since `f396d684` (only the
  word "axiom" in the header comment of `Lib/AxiomAudit.lean`); `git diff --check f396d684 HEAD` → no
  output; ledger SHA-256 `52e52ef0664c1136a6c737c0c3d2221d680857f07931dae274fd9562cc45f138`.

## Amendment packet 2026-10-27 (ledger cff9368f…)

Seat: Claude Opus 5.5, high effort; branch `seat/stage6-algebra-K3-amend` from center/native `736d89df`.
Frozen inputs verified before editing: ledger SHA-256
`cff9368f521162089f96dd10b650692c8417f2bf50ba961a50d1bf140c820bbb`, textbook
`9011272d8bbe39880a795850f8fe72734dbc66f30cb2740ab9c50b20b39da9e3`, decomposition
`12c00f1e8e60cc0949706cfe9277f8f1fb64c24d114d2e97354a99f897155a2e`; GO = "Final GO 2026-10-27 —
review-drifts amendment after corrections" of `LIB_MAPPING_TORUS_TRANSLATIONS_LEDGER_REVIEW.md`, whose §5
is the work list; amendment receipt `ALGEBRA_K3_REVIEW_AMENDMENT_RECEIPT.md` §"Stage-6 re-implementation
list". The source deltas equal the reviewed scratch overlays
(`/home/goblin/seats/amend-algebra-K3-review/scratch/overlay-src/`, hashes as in that receipt): a diff of
every production file against its overlay (minus the overlay's attribution line) shows only the
verbatim moves, the removal of `hT2` (below) and the docstring adjustments listed below.

### Commits (ledger order; registrations append one section per boundary at the end of `Lib/AxiomAudit.lean`)

| Commit | Boundary | Change |
|---|---|---|
| `f8f0dc49` | B04 | register 13 (`affineLift` … `torusHomeomorph_base`) |
| `da6365bc` | B06 | register `section_zpow`, `translateMap`, `exists_smooth_local_lift` |
| `02e0cd5f` | B08 | register `exists_lift` |
| `8238e773` | B12 | `interpolate_covariant` loses `private` (type and body unchanged); register it and `exists_adjust` |
| `3db0f8f9` | B14 | register `descend`, `Intertwiner.map_lattice` |
| `b8a49bd4` | B16 | register `monodromy_nilpotent` |
| `1e8e1dfb` | B19 | register `contMDiff_total_of_comp`, `untwist_smooth` |
| `c121b751` | B22 | register `scaledSection`, `familyScaled`, `familyCutoff`, `familyCutoff_mk`, `familyCutoff_joint` |
| `ca55dea5` | B23 | `Collar.boundary_extension` without `hb`, `hr`; register the 8 `Collar.extend*`/`symm_apply_of_not_mem`/`extend_family` helpers |
| `d2e0e92d` | B24 | `Collar.open_end_extension` without `[T2Space O]`, `hd`, `hda`, `hr`; `joint_end_correction` without `[T2Space O]`; `smooth_joint_end_correction` without `[T2Space O]`, `hb`; the one call `Collar.open_end_extension a d e he hc Jiso hs`; consumer `native_gluing_comparison` loses its `have hT2 : T2Space (nativeData.Total paperData.cuspShift)` (only needed for the removed instance) |
| `e322b613` | B25 | `Collar.end_family_extension` without `[CompactSpace A]`, `[TopologicalSpace S]`, `[T2Space O]` |
| `a8458887` | B26 | register `isLocalDiffeomorph_of_openEmbedding`, `contMDiffAt_extChartAt_comp_of_eventuallyEq`, `homeomorph_chartAt_eventuallyEq` |
| `52370916` | B28/B29 | retire the 11 shrink/compareShrunk declarations (one commit: `compareShrunk*` use `shrinkHomeomorph`/`shrinkCap*`) |
| `da10a234` | B28 | register `capMap`, `capMap_apply`, `capMap_of_not_mem`, `capMap_of_mem`, `continuous_capMap` |
| `37091042` | B29 | register `compareAlong`, `compareAlong_inr`, `pushed_homeomorph_smooth`, `contMDiff_capMap` |
| `56295ff7` | B33 | retire `EquivariantAffine.interpolate`, `smooth_interpolation` |
| `f45ad997` | B34 | add `EquivariantAffine.preciseSlices_of_proper` right after `proper_slices` (the checked projection proof); register it |
| `0bb1da5f` | B35/B36 | the shared `variable` lines of the smooth section drop `[ContinuousSMul G U]`, `[T2Space (MulAction.orbitRel.Quotient G U)]`: restates `invariant_bump`, `invariant_partition` (B35) and `smooth_section` (B36) in one commit (they share the variables); register `isOpen_saturation`, `locallyFinite_translates`, `invariant_bump` |
| `76713fc7` | B37 | register `toLatticeData`, `exists_lift` |
| `42aff460` | B38 | `realize_smooth` without the same two instances (continuous statements unchanged); register `cocycle_real`, `sectionOf`, `exists_adjust`, `interpolate_equivariant` |
| `d5b56e2b` | B44 | register `MappingTorus.torusCongr`, `torusCongr_mk` |
| `9ab1c106` | B53 | `native_smooth_gluing_of_extension` without `heq` (kept on `native_gluing_comparison`) |

Focused checks: after each Lean change `lake.sh build` of the touched module and its in-tree consumers up to
`Center.Native.Algebra.MappingTorusTranslations` (and the affected `Unused` modules) — every one
`Build completed successfully`; no new warning in a touched declaration (the build replays pre-existing
warnings, e.g. the unused `heq` of `native_smooth_gluing_of_extension`, which disappears with B53). All 59
pre-existing registered names were probed at the base (`#check` + `#print axioms`, all `[propext,
Classical.choice, Quot.sound]` except `Collar.symm_apply_of_not_mem` → `[Quot.sound]`);
`interpolate_covariant`, `exists_adjust`, `preciseSlices_of_proper` were probed after their commits
(`[propext, Classical.choice, Quot.sound]`).

Docstrings adjusted to the restated hypotheses (statements say what the declarations now assume):
`boundary_extension` ("preserving the collar parameter" dropped), `open_end_extension` ("of a Hausdorff
space, preserving the end parameter" dropped), `end_family_extension` ("of a compact `A`" → "of `A`"),
the module docstring of `TranslationCollar` ("of a Hausdorff space" dropped), of the smooth
`AffineSections` and `smooth_section` ("Hausdorff and paracompact" → "paracompact"), and of the
topological `AffineSections` (sentence on affine interpolation dropped with the move).

### Unused moves (verbatim, names preserved; `Unused.lean` imports and module list updated)

- `Unused/Topology/Gluing/OpenEmbedding.lean` (imports `Lib.Topology.Gluing.OpenEmbedding`):
  `Glue.shrinkCap`, `shrinkCap_of_mem`, `shrinkCap_val`, `shrinkHomeomorph`, `shrinkHomeomorph_inl`,
  `shrinkHomeomorph_inr`, `compareShrunk`, `compareShrunk_inl`, `compareShrunk_inr` (source lines
  624–747 of the base file, byte-identical).
- `Unused/Geometry/Manifold/Gluing/OpenEmbedding.lean` (imports the Lib smooth gluing file and the
  previous Unused module): `Glue.shrink_smooth`, `compareShrunk_smooth` (base lines 730–844), with
  verbatim private copies of `contMDiffAt_of_comp_localDiffeo` and `smooth_of_piecewise'` (base lines
  420–451; the originals stay private in place, the live proofs use them).
- `Unused/Topology/Equivariant/AffineSections.lean`: `EquivariantAffine.interpolate`,
  `smooth_interpolation` (base lines 204–237).
- Their `#check`/`#print axioms` lines leave `Lib/AxiomAudit.lean` (the B28, B29, B33 sections; the only
  non-append edits of the audit) and become in-file `#print axioms` of the Unused modules: all 13
  `[propext, Classical.choice, Quot.sound]`. Production imports no Unused module.
- The two dead imports (`AffineQuotient`, `SquareZeroWinding`) were already gone at the base (matches
  `imports.production`).

### Environment comparison (`pp.all` types + value hashes of every constant of the 15 K3 modules, base `736d89df` vs head)

1043 constants at the base. Removed from the 15 modules: the 13 retired declarations and their
auxiliary constants (23 names), and the private `interpolate_covariant` with its two `_abel` auxiliaries;
added: `preciseSlices_of_proper` and the public `interpolate_covariant` (+ 2 auxiliaries). Type changed:
exactly the ten restatements. Value changed with unchanged type: `native_gluing_comparison` (the `hT2`
instance and the call arity) and the four consumers of `interpolate_covariant` (`isotopic_iff`,
`smoothIsotopic_iff`, `interval_joint_isotopy`, `interval_joint_smooth_isotopy`: the name lost its
private prefix). Every other constant is byte-identical. Including the Unused modules: the 21 moved
topological/affine constants are identical in type and value; `shrink_smooth`, `compareShrunk_smooth` have
identical types and differ in value only by referring to the private copies.

### Reviewer probes re-run on this head (the correction seat's sources, imports pointed at the real modules)

`PrimarySignatures.lean` (nine changed primary signatures as literal types, `autoImplicit false`),
`RecordedSignatures.lean` (all added signatures in their source contexts), `ExactTypes.lean`,
`Representations.lean`, `K3Review_InterfaceConsumerCheck.lean` (all 321 outputs): all exit 0, no error;
the consumer prints 320 `[propext, Classical.choice, Quot.sound]` lines and one axiom-free
(`EquivariantAffine.saturation`). Every one of the 321 recorded outputs has a `#print axioms` line in
`Lib/AxiomAudit.lean` or `Center/Proof/AxiomAudit.lean`; none of the 13 retired names has one.

### Final check (head `9ab1c106` + this receipt)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10018 jobs).` 7701 axiom lines (6599 Lib audit, 971 Center audit, 131
  Unused; wrapped multi-line axiom lists counted once): 7387 × `[propext, Classical.choice, Quot.sound]`, 221 × `[propext, Quot.sound]`, 49 ×
  `[propext]`, 3 × `[Quot.sound]`, 41 × none; nothing outside the allowed three, no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9683 jobs).`;
  only the sanctioned `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps empty (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center, `Center` → Hopf, nothing
  outside `Unused/` and `Unused.lean` imports Unused); no `sorry`/`axiom`/`opaque`/`native_decide` in
  changed `.lean` files (only the header word "axiom" of `Lib/AxiomAudit.lean`); `git diff --check
  736d89df HEAD` empty.
- closure (`scripts/closure_count.lean`): `Center.Native.mathoverflow_1973_of_native` → `103200
  constants, 0 from modules with prefix Shared.Proof.LCP` / `0 … Hopf` (unchanged);
  `native_gluing_comparison` → `39242 constants, 0` / `0` (was 39490: the removed `hT2` was the only use
  of `total_topology` — Hausdorffness, second countability and compactness of `A_{M,c}` — in this
  closure; `closure_decls.lean` now lists `MappingTorus.LatticeModel.Data.total_topology` as OUT);
  `native_smooth_gluing_of_extension` → `38338 constants, 0` / `0` (was 39934: `heq` and the
  defect it mentions are gone from the statement).

### Returns

None. Every record elaborated as stated; no Stage-5 return.

## Review fixes 2026-10-27 (amendment packet)

Review: `/home/goblin/s6-notes/review/stage6-algebra-K3-amend-FABLE-REVIEW.md` (MERGEABLE WITH FIXES).
Fix seat: Claude Opus 5.5, medium effort. One commit per item.

1. F1 — done (`6d61e6de`): the commit table and the final-check head of the amendment section, and the
   commit column of `PROGRESS.md`, use this branch's commits (trailer-rewrite map, 23 rows); every SHA of the
   table is in `git log 736d89df..HEAD`.
2. F2 — done (`6d659b3b`): axiom-line totals recounted from a fresh `lake.sh build Lib.AxiomAudit
   Center.Proof.AxiomAudit Unused` log (wrapped lists joined): 7701 = 6599 Lib + 971 Center + 131 Unused;
   7387 × triple, 221 × `[propext, Quot.sound]`, 49 × `[propext]`, 3 × `[Quot.sound]`, 41 × none — equal to
   the review's count; source `#print axioms` counts 6599 / 971 / 131.
3. F3 — done (`2d32d711`): the unused `have hr` in `joint_end_correction`
   (`Lib/Topology/MappingTorus/TranslationCollar.lean:318`) removed; statement unchanged, proof term
   changes. Focused build of `TranslationCollar`, `Center.Native.Algebra.MappingTorusTranslations` and
   `Unused.Topology.MappingTorus.TranslationCollar` green first try.
4. This section — done.

F4 (three pre-existing unused `Glue` simp lemmas) is out of scope; not touched.

Check after F3: `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
`Build completed successfully (10018 jobs).`, 7701 axiom lines as in item 2, no `sorryAx`. Closure
(`scripts/closure_count.lean`), unchanged: `Center.Native.mathoverflow_1973_of_native` 103200 / 0
Shared.Proof.LCP / 0 Hopf; `native_gluing_comparison` 39242 / 0 / 0; `native_smooth_gluing_of_extension`
38338 / 0 / 0. `git diff --check 736d89df HEAD` clean.

### For the owner (review §6, ranked; no decision taken)

1. Apply `joint_end_correction` directly through the native end embedding in `native_gluing_comparison`
   (≈ −15 lines in the CHARGED proof; no new statement).
2. One closed-support extension lemma with `boundary_extension` and `open_end_extension` as corollaries
   (≈ −40 lines; needs an N23/N24 ledger amendment).
3. Make the universe-general `smooth_of_piecewise'` the public N26 lemma, removing the private helper pair
   and its two Unused copies (≈ −60 lines; N26 ledger amendment).
