# K1 — verbatim `#check @` output of the 150 external APIs at `304a1391`

In the order of first use in ledger §2.

```text
AddGroupExtension : (N : Type u_1) →
  (E : Type u_2) → (G : Type u_3) → [AddGroup N] → [AddGroup E] → [AddGroup G] → Type (max (max u_1 u_2) u_3)
GroupExtension : (N : Type u_1) →
  (E : Type u_2) → (G : Type u_3) → [Group N] → [Group E] → [Group G] → Type (max (max u_1 u_2) u_3)
@AddGroupExtension.Equiv : {N : Type u_1} →
  {E : Type u_2} →
    {G : Type u_3} →
      [inst : AddGroup N] →
        [inst_1 : AddGroup E] →
          [inst_2 : AddGroup G] →
            AddGroupExtension N E G →
              {E' : Type u_4} → [inst_3 : AddGroup E'] → AddGroupExtension N E' G → Type (max u_2 u_4)
@LinearEquiv.toAddEquiv : {R : Type u_1} →
  {S : Type u_2} →
    [inst : Semiring R] →
      [inst_1 : Semiring S] →
        {σ : R →+* S} →
          {σ' : S →+* R} →
            [inst_2 : RingHomInvPair σ σ'] →
              [inst_3 : RingHomInvPair σ' σ] →
                {M : Type u_3} →
                  {M₂ : Type u_4} →
                    [inst_4 : AddCommMonoid M] →
                      [inst_5 : AddCommMonoid M₂] →
                        [inst_6 : Module R M] → [inst_7 : Module S M₂] → (M ≃ₛₗ[σ] M₂) → M ≃+ M₂
@CyclicIntegralAlgebra.primitiveCharacterEquiv : {M : Type u_1} →
  [inst : AddCommGroup M] →
    [inst_1 : Module ℤ M] → (γ : M →ₗ[ℤ] ℤ) → (v : M) → (σ : ℤ) → σ = 1 ∨ σ = -1 → γ v = σ → M ≃ₗ[ℤ] ℤ × ↥γ.ker
@CyclicIntegralAlgebra.primitiveCharacterEquiv_symm : ∀ {M : Type u_1} [inst : AddCommGroup M] [inst_1 : Module ℤ M]
  (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hv : γ v = σ) (n : ℤ) (k : ↥γ.ker),
  (CyclicIntegralAlgebra.primitiveCharacterEquiv γ v σ hσ hv).symm (n, k) = n • v + ↑k
@Module.FreeIntSubmodule.submodule_free_int : ∀ {M : Type u_1} [inst : AddCommGroup M] [inst_1 : Module ℤ M]
  [Module.Free ℤ M] (N : Submodule ℤ M), Module.Free ℤ ↥N
@AddGroupExtension.rightHom_inl : ∀ {N : Type u_1} {E : Type u_2} {G : Type u_3} [inst : AddGroup N]
  [inst_1 : AddGroup E] [inst_2 : AddGroup G] (S : AddGroupExtension N E G) (n : N), S.rightHom (S.inl n) = 0
@map_mul : ∀ {M : Type u_1} {N : Type u_2} {F : Type u_3} [inst : Mul M] [inst_1 : Mul N] [inst_2 : FunLike F M N]
  [MulHomClass F M N] (f : F) (x y : M), f (x * y) = f x * f y
@map_zsmul : ∀ {G : Type u_1} {H : Type u_2} {F : Type u_3} [inst : FunLike F G H] [inst_1 : AddGroup G]
  [inst_2 : SubtractionMonoid H] [AddMonoidHomClass F G H] (f : F) (n : ℤ) (g : G), f (n • g) = n • f g
@LinearEquiv.apply_symm_apply : ∀ {R : Type u_1} {S : Type u_2} {M : Type u_3} {M₂ : Type u_4} [inst : Semiring R]
  [inst_1 : Semiring S] [inst_2 : AddCommMonoid M] [inst_3 : AddCommMonoid M₂] {module_M : Module R M}
  {module_S_M₂ : Module S M₂} {σ : R →+* S} {σ' : S →+* R} {re₁ : RingHomInvPair σ σ'} {re₂ : RingHomInvPair σ' σ}
  (e : M ≃ₛₗ[σ] M₂) (c : M₂), e (e.symm c) = c
AddMonoidHom.inl : (M : Type u_1) → (N : Type u_2) → [inst : AddZeroClass M] → [inst_1 : AddZeroClass N] → M →+ M × N
AddMonoidHom.snd : (M : Type u_1) → (N : Type u_2) → [inst : AddZeroClass M] → [inst_1 : AddZeroClass N] → M × N →+ N
@AddEquiv.toIntLinearEquiv : {M : Type u_1} →
  {M₂ : Type u_2} →
    [inst : AddCommGroup M] →
      [inst_1 : AddCommGroup M₂] → {modM : Module ℤ M} → {modM₂ : Module ℤ M₂} → M ≃+ M₂ → M ≃ₗ[ℤ] M₂
@AddEquiv.trans : {M : Type u_1} →
  {N : Type u_2} → {P : Type u_3} → [inst : Add M] → [inst_1 : Add N] → [inst_2 : Add P] → M ≃+ N → N ≃+ P → M ≃+ P
@map_sub : ∀ {G : Type u_1} {H : Type u_2} {F : Type u_3} [inst : FunLike F G H] [inst_1 : AddGroup G]
  [inst_2 : SubtractionMonoid H] [AddMonoidHomClass F G H] (f : F) (a b : G), f (a - b) = f a - f b
@AddEquiv.symm : {M : Type u_1} → {N : Type u_2} → [inst : Add M] → [inst_1 : Add N] → M ≃+ N → N ≃+ M
CategoryTheory.Groupoid : Type u_2 → Type (max u_2 (u_1 + 1))
CategoryTheory.Equivalence : (C : Type u_3) →
  (D : Type u_4) →
    [CategoryTheory.Category.{u_1, u_3} C] →
      [CategoryTheory.Category.{u_2, u_4} D] → Type (max (max (max u_3 u_4) u_1) u_2)
@CategoryTheory.Functor.asEquivalence : {C : Type u_3} →
  [inst : CategoryTheory.Category.{u_1, u_3} C] →
    {D : Type u_4} →
      [inst_1 : CategoryTheory.Category.{u_2, u_4} D] → (F : CategoryTheory.Functor C D) → [F.IsEquivalence] → C ≌ D
@QuotientAddGroup.mk' : {G : Type u_1} → [inst : AddGroup G] → (N : AddSubgroup G) → [nN : N.Normal] → G →+ G ⧸ N
@AddMonoidHom.range : {G : Type u_1} →
  [inst : AddGroup G] → {N : Type u_2} → [inst_1 : AddGroup N] → (G →+ N) → AddSubgroup N
@Finset.sum_range_succ : ∀ {M : Type u_1} [inst : AddCommMonoid M] (f : ℕ → M) (n : ℕ),
  ∑ x ∈ Finset.range (n + 1), f x = ∑ x ∈ Finset.range n, f x + f n
@map_pow : ∀ {G : Type u_1} {H : Type u_2} {F : Type u_3} [inst : FunLike F G H] [inst_1 : Monoid G] [inst_2 : Monoid H]
  [MonoidHomClass F G H] (f : F) (a : G) (n : ℕ), f (a ^ n) = f a ^ n
@CyclicIntegralAlgebra.sign_mul_self : ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 → σ * σ = 1
@AddSubgroup.zmultiples : {G : Type u_1} → [inst : AddGroup G] → G → AddSubgroup G
@Int.isUnit_iff : ∀ {u : ℤ}, IsUnit u ↔ u = 1 ∨ u = -1
@Module.End.mul_apply : ∀ {R : Type u_1} {M : Type u_2} [inst : Semiring R] [inst_1 : AddCommMonoid M]
  [inst_2 : Module R M] (f g : Module.End R M) (x : M), (f * g) x = f (g x)
@Monoid.CoprodI.lift : {ι : Type u_1} →
  {M : ι → Type u_2} →
    [inst : (i : ι) → Monoid (M i)] →
      {N : Type u_3} → [inst_1 : Monoid N] → ((i : ι) → M i →* N) ≃ (Monoid.CoprodI M →* N)
@Monoid.Coprod.lift : {M : Type u_1} →
  {N : Type u_2} →
    {P : Type u_3} →
      [inst : MulOneClass M] →
        [inst_1 : MulOneClass N] → [inst_2 : Monoid P] → (M →* P) → (N →* P) → Monoid.Coprod M N →* P
@Monoid.Coprod.lift_unique : ∀ {M : Type u_1} {N : Type u_2} {P : Type u_3} [inst : MulOneClass M]
  [inst_1 : MulOneClass N] [inst_2 : Monoid P] {f : M →* P} {g : N →* P} {fg : Monoid.Coprod M N →* P},
  fg.comp Monoid.Coprod.inl = f → fg.comp Monoid.Coprod.inr = g → fg = Monoid.Coprod.lift f g
@Monoid.Coprod.liftEquiv : {M : Type u_1} →
  {N : Type u_2} →
    {P : Type u_3} →
      [inst : MulOneClass M] →
        [inst_1 : MulOneClass N] → [inst_2 : Monoid P] → (M →* P) × (N →* P) ≃ (Monoid.Coprod M N →* P)
@Monoid.CoprodI.Word.equiv : {ι : Type u_1} →
  {M : ι → Type u_2} →
    [inst : (i : ι) → Monoid (M i)] →
      [DecidableEq ι] → [(i : ι) → DecidableEq (M i)] → Monoid.CoprodI M ≃ Monoid.CoprodI.Word M
@Monoid.CoprodI.Word.prod : {ι : Type u_1} →
  {M : ι → Type u_2} → [inst : (i : ι) → Monoid (M i)] → Monoid.CoprodI.Word M → Monoid.CoprodI M
TensorProduct.mk : (R : Type u_1) →
  [inst : CommSemiring R] →
    (M : Type u_2) →
      (N : Type u_3) →
        [inst_1 : AddCommMonoid M] →
          [inst_2 : AddCommMonoid N] →
            [inst_3 : Module R M] → [inst_4 : Module R N] → M →ₗ[R] N →ₗ[R] TensorProduct R M N
@TensorProduct.AlgebraTensorModule.map : {R : Type u_1} →
  {A : Type u_2} →
    {M : Type u_3} →
      {N : Type u_4} →
        {P : Type u_5} →
          {Q : Type u_6} →
            [inst : CommSemiring R] →
              [inst_1 : Semiring A] →
                [inst_2 : Algebra R A] →
                  [inst_3 : AddCommMonoid M] →
                    [inst_4 : Module R M] →
                      [inst_5 : Module A M] →
                        [inst_6 : IsScalarTower R A M] →
                          [inst_7 : AddCommMonoid N] →
                            [inst_8 : Module R N] →
                              [inst_9 : AddCommMonoid P] →
                                [inst_10 : Module R P] →
                                  [inst_11 : Module A P] →
                                    [inst_12 : IsScalarTower R A P] →
                                      [inst_13 : AddCommMonoid Q] →
                                        [inst_14 : Module R Q] →
                                          (M →ₗ[A] P) → (N →ₗ[R] Q) → TensorProduct R M N →ₗ[A] TensorProduct R P Q
@TensorProduct.AlgebraTensorModule.congr : {R : Type u_1} →
  {A : Type u_2} →
    {M : Type u_3} →
      {N : Type u_4} →
        {P : Type u_5} →
          {Q : Type u_6} →
            [inst : CommSemiring R] →
              [inst_1 : Semiring A] →
                [inst_2 : Algebra R A] →
                  [inst_3 : AddCommMonoid M] →
                    [inst_4 : Module R M] →
                      [inst_5 : Module A M] →
                        [inst_6 : IsScalarTower R A M] →
                          [inst_7 : AddCommMonoid N] →
                            [inst_8 : Module R N] →
                              [inst_9 : AddCommMonoid P] →
                                [inst_10 : Module R P] →
                                  [inst_11 : Module A P] →
                                    [inst_12 : IsScalarTower R A P] →
                                      [inst_13 : AddCommMonoid Q] →
                                        [inst_14 : Module R Q] →
                                          (M ≃ₗ[A] P) → (N ≃ₗ[R] Q) → TensorProduct R M N ≃ₗ[A] TensorProduct R P Q
moduleTopology : (R : Type u_1) → [TopologicalSpace R] → (A : Type u_2) → [Add A] → [SMul R A] → TopologicalSpace A
SemidirectProduct : (N : Type u_1) →
  (G : Type u_2) → [inst : Group N] → [inst_1 : Group G] → (G →* MulAut N) → Type (max u_1 u_2)
@SemidirectProduct.inl : {N : Type u_1} →
  {G : Type u_2} → [inst : Group N] → [inst_1 : Group G] → {φ : G →* MulAut N} → N →* N ⋊[φ] G
@SemidirectProduct.rightHom : {N : Type u_1} →
  {G : Type u_2} → [inst : Group N] → [inst_1 : Group G] → {φ : G →* MulAut N} → N ⋊[φ] G →* G
@SemidirectProduct.range_inl_eq_ker_rightHom : ∀ {N : Type u_1} {G : Type u_2} [inst : Group N] [inst_1 : Group G]
  {φ : G →* MulAut N}, SemidirectProduct.inl.range = SemidirectProduct.rightHom.ker
@PresentedGroup : {α : Type u_1} → Set (FreeGroup α) → Type u_1
@PresentedGroup.mk_surjective : ∀ {α : Type u_1} (rels : Set (FreeGroup α)),
  Function.Surjective ⇑(PresentedGroup.mk rels)
@PresentedGroup.toGroup : {α : Type u_1} →
  {G : Type u_2} →
    [inst : Group G] →
      {f : α → G} → {rels : Set (FreeGroup α)} → (∀ r ∈ rels, (FreeGroup.lift f) r = 1) → PresentedGroup rels →* G
@PresentedGroup.toGroup.unique : ∀ {α : Type u_1} {G : Type u_2} [inst : Group G] {f : α → G} {rels : Set (FreeGroup α)}
  (h : ∀ r ∈ rels, (FreeGroup.lift f) r = 1) (g : PresentedGroup rels →* G),
  (∀ (x : α), g (PresentedGroup.of x) = f x) → ∀ {x : PresentedGroup rels}, g x = (PresentedGroup.toGroup h) x
@FreeGroup.lift : {α : Type u_1} → {β : Type u_2} → [inst : Group β] → (α → β) ≃ (FreeGroup α →* β)
@Subgroup.closure : {G : Type u_1} → [inst : Group G] → Set G → Subgroup G
@MonoidHom.range : {G : Type u_1} → [inst : Group G] → {N : Type u_2} → [inst_1 : Group N] → (G →* N) → Subgroup N
@conj_pow : ∀ {α : Type u_1} [inst : Group α] {i : ℕ} {a b : α}, (a * b * a⁻¹) ^ i = a * b ^ i * a⁻¹
@pow_succ : ∀ {M : Type u_1} [inst : Monoid M] (a : M) (n : ℕ), a ^ (n + 1) = a ^ n * a
@GroupExtension.Equiv : {N : Type u_1} →
  {E : Type u_2} →
    {G : Type u_3} →
      [inst : Group N] →
        [inst_1 : Group E] →
          [inst_2 : Group G] →
            GroupExtension N E G → {E' : Type u_4} → [inst_3 : Group E'] → GroupExtension N E' G → Type (max u_2 u_4)
@Continuous.quotient_lift : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  {s : Setoid X} {f : X → Y}, Continuous f → ∀ (hs : ∀ (a b : X), a ≈ b → f a = f b), Continuous (Quotient.lift f hs)
@Continuous.quotient_map' : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  {s : Setoid X} {t : Setoid Y} {f : X → Y},
  Continuous f → ∀ (H : Relator.LiftFun (⇑s) (⇑t) f f), Continuous (Quotient.map' f H)
@Homeomorph.prodCongr : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        {X' : Type u_3} →
          {Y' : Type u_4} →
            [inst_2 : TopologicalSpace X'] → [inst_3 : TopologicalSpace Y'] → X ≃ₜ X' → Y ≃ₜ Y' → X × Y ≃ₜ X' × Y'
Nat.lcm : ℕ → ℕ → ℕ
@Int.dvd_of_dvd_mul_right_of_gcd_one : ∀ {a b c : ℤ}, a ∣ b * c → a.gcd b = 1 → a ∣ c
@Monoid.CoprodI.eq_one_or_exists_conj_of_isOfFinOrder : ∀ {ι : Type u_1} {G : ι → Type u_2}
  [inst : (i : ι) → Group (G i)] [DecidableEq ι] [(i : ι) → DecidableEq (G i)] (g : Monoid.CoprodI G),
  IsOfFinOrder g → g = 1 ∨ ∃ k x u, g = u * Monoid.CoprodI.of x * u⁻¹
@Monoid.CoprodI.NeWord.not_isOfFinOrder_prod : ∀ {ι : Type u_1} {G : ι → Type u_2} [inst : (i : ι) → Group (G i)]
  [DecidableEq ι] [(i : ι) → DecidableEq (G i)] {i j : ι} (w : Monoid.CoprodI.NeWord G i j),
  j ≠ i → ¬IsOfFinOrder w.prod
@QuotientAddGroup.isQuotientMap_mk : ∀ {G : Type u_1} [inst : TopologicalSpace G] [inst_1 : AddGroup G]
  (N : AddSubgroup G), Topology.IsQuotientMap QuotientAddGroup.mk
@QuotientAddGroup.isOpenMap_coe : ∀ {G : Type u_1} [inst : TopologicalSpace G] [inst_1 : AddGroup G]
  [SeparatelyContinuousAdd G] {N : AddSubgroup G}, IsOpenMap QuotientAddGroup.mk
@AddCircle : {𝕜 : Type u_1} → [AddCommGroup 𝕜] → 𝕜 → Type u_1
ConnectedComponents : (α : Type u_1) → [TopologicalSpace α] → Type u_1
@AddCircle.addOrderOf_div_of_gcd_eq_one : ∀ {𝕜 : Type u_1} [inst : Field 𝕜] {p : 𝕜} [inst_1 : LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜] [hp : Fact (0 < p)] {m n : ℕ}, 0 < n → m.gcd n = 1 → addOrderOf ↑(↑m / ↑n * p) = n
@Submodule.liftQ : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (p : Submodule R M) →
            {R₂ : Type u_3} →
              {M₂ : Type u_4} →
                [inst_3 : Ring R₂] →
                  [inst_4 : AddCommGroup M₂] →
                    [inst_5 : Module R₂ M₂] → {τ₁₂ : R →+* R₂} → (f : M →ₛₗ[τ₁₂] M₂) → p ≤ f.ker → M ⧸ p →ₛₗ[τ₁₂] M₂
@QuotientAddGroup.lift : {G : Type u_1} →
  {M : Type u_2} →
    [inst : AddGroup G] →
      [inst_1 : AddMonoid M] → (N : AddSubgroup G) → [nN : N.Normal] → (φ : G →+ M) → N ≤ φ.ker → G ⧸ N →+ M
@QuotientGroup.mk' : {G : Type u_1} → [inst : Group G] → (N : Subgroup G) → [nN : N.Normal] → G →* G ⧸ N
@Submodule.liftQ_apply : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : Module R M]
  (p : Submodule R M) {R₂ : Type u_3} {M₂ : Type u_4} [inst_3 : Ring R₂] [inst_4 : AddCommGroup M₂]
  [inst_5 : Module R₂ M₂] {τ₁₂ : R →+* R₂} (f : M →ₛₗ[τ₁₂] M₂) {h : p ≤ f.ker} (x : M),
  (p.liftQ f h) (Submodule.Quotient.mk x) = f x
@LinearMap.quotKerEquivRange : {R : Type u_1} →
  {M : Type u_2} →
    {M₂ : Type u_3} →
      [inst : Ring R] →
        [inst_1 : AddCommGroup M] →
          [inst_2 : AddCommGroup M₂] →
            [inst_3 : Module R M] → [inst_4 : Module R M₂] → (f : M →ₗ[R] M₂) → (M ⧸ f.ker) ≃ₗ[R] ↥f.range
@Submodule.mapQ : {R : Type u_1} →
  {M : Type u_2} →
    [inst : Ring R] →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (p : Submodule R M) →
            {R₂ : Type u_3} →
              {M₂ : Type u_4} →
                [inst_3 : Ring R₂] →
                  [inst_4 : AddCommGroup M₂] →
                    [inst_5 : Module R₂ M₂] →
                      {τ₁₂ : R →+* R₂} →
                        (q : Submodule R₂ M₂) → (f : M →ₛₗ[τ₁₂] M₂) → p ≤ Submodule.comap f q → M ⧸ p →ₛₗ[τ₁₂] M₂ ⧸ q
@Submodule.mapQ_comp : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : Module R M]
  (p : Submodule R M) {R₂ : Type u_3} {M₂ : Type u_4} [inst_3 : Ring R₂] [inst_4 : AddCommGroup M₂]
  [inst_5 : Module R₂ M₂] {τ₁₂ : R →+* R₂} {R₃ : Type u_5} {M₃ : Type u_6} [inst_6 : Ring R₃] [inst_7 : AddCommGroup M₃]
  [inst_8 : Module R₃ M₃] (p₂ : Submodule R₂ M₂) (p₃ : Submodule R₃ M₃) {τ₂₃ : R₂ →+* R₃} {τ₁₃ : R →+* R₃}
  [inst_9 : RingHomCompTriple τ₁₂ τ₂₃ τ₁₃] (f : M →ₛₗ[τ₁₂] M₂) (g : M₂ →ₛₗ[τ₂₃] M₃) (hf : p ≤ Submodule.comap f p₂)
  (hg : p₂ ≤ Submodule.comap g p₃) (h : optParam (p ≤ Submodule.comap f (Submodule.comap g p₃)) ⋯),
  p.mapQ p₃ (g ∘ₛₗ f) h = p₂.mapQ p₃ g hg ∘ₛₗ p.mapQ p₂ f hf
@Submodule.mapQ_id : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : Module R M]
  (p : Submodule R M) (h : optParam (p ≤ Submodule.comap LinearMap.id p) ⋯), p.mapQ p LinearMap.id h = LinearMap.id
@LinearMap.dualMap : {R : Type u_1} →
  {M₁ : Type u_2} →
    {M₂ : Type u_3} →
      [inst : CommSemiring R] →
        [inst_1 : AddCommMonoid M₁] →
          [inst_2 : Module R M₁] →
            [inst_3 : AddCommMonoid M₂] →
              [inst_4 : Module R M₂] → (M₁ →ₗ[R] M₂) → Module.Dual R M₂ →ₗ[R] Module.Dual R M₁
@Module.End.oneAddSMulEquiv : {R : Type u_1} →
  {M : Type u_2} →
    [inst : CommRing R] →
      [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → (N : Module.End R M) → N * N = 0 → R → M ≃ₗ[R] M
@Module.free_iff_isTorsionFree : ∀ {R : Type u_1} [inst : CommRing R] {M : Type u_2} [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] [IsPrincipalIdealRing R] [IsDomain R] [Module.Finite R M],
  Module.Free R M ↔ Module.IsTorsionFree R M
@Submodule.finiteQuotient_iff : ∀ {M : Type u_1} [inst : AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  (N : Submodule ℤ M), Finite (M ⧸ N) ↔ Module.finrank ℤ ↥N = Module.finrank ℤ M
@LinearMap.toMatrix : {R : Type u_1} →
  [inst : CommSemiring R] →
    {m : Type u_2} →
      {n : Type u_3} →
        [Fintype n] →
          [Finite m] →
            [DecidableEq n] →
              {M₁ : Type u_4} →
                {M₂ : Type u_5} →
                  [inst_4 : AddCommMonoid M₁] →
                    [inst_5 : AddCommMonoid M₂] →
                      [inst_6 : Module R M₁] →
                        [inst_7 : Module R M₂] →
                          Module.Basis n R M₁ → Module.Basis m R M₂ → (M₁ →ₗ[R] M₂) ≃ₗ[R] Matrix m n R
@Submodule.finiteQuotientOfFreeOfRankEq : ∀ {M : Type u_1} [inst : AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  (N : Submodule ℤ M), Module.finrank ℤ ↥N = Module.finrank ℤ M → Finite (M ⧸ N)
@Submodule.ker_liftQ : ∀ {R : Type u_1} {M : Type u_2} [inst : Ring R] [inst_1 : AddCommGroup M] [inst_2 : Module R M]
  (p : Submodule R M) {R₂ : Type u_3} {M₂ : Type u_4} [inst_3 : Ring R₂] [inst_4 : AddCommGroup M₂]
  [inst_5 : Module R₂ M₂] {τ₁₂ : R →+* R₂} (f : M →ₛₗ[τ₁₂] M₂) (h : p ≤ f.ker),
  (p.liftQ f h).ker = Submodule.map p.mkQ f.ker
@exteriorPower.alternatingMapLinearEquiv : {R : Type u_1} →
  [inst : CommRing R] →
    {n : ℕ} →
      {M : Type u_2} →
        {N : Type u_3} →
          [inst_1 : AddCommGroup M] →
            [inst_2 : Module R M] →
              [inst_3 : AddCommGroup N] → [inst_4 : Module R N] → M [⋀^Fin n]→ₗ[R] N ≃ₗ[R] ↥(⋀[R]^n M) →ₗ[R] N
exteriorPower.ιMulti : (R : Type u_1) →
  [inst : CommRing R] →
    (n : ℕ) → {M : Type u_2} → [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → M [⋀^Fin n]→ₗ[R] ↥(⋀[R]^n M)
exteriorPower.wedge : (R : Type u_1) →
  [inst : CommRing R] →
    {M : Type u_2} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] → (p q : ℕ) → ↥(⋀[R]^p M) →ₗ[R] ↥(⋀[R]^q M) →ₗ[R] ↥(⋀[R]^(p + q) M)
exteriorPower.pairingDual : (R : Type u_1) →
  (M : Type u_2) →
    [inst : CommRing R] →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] → (n : ℕ) → ↥(⋀[R]^n (Module.Dual R M)) →ₗ[R] Module.Dual R ↥(⋀[R]^n M)
exteriorPower.finBasis : (R : Type u_1) →
  [inst : CommRing R] → (m n : ℕ) → Module.Basis (↑(Set.powersetCard (Fin m) n)) R ↥(⋀[R]^n (Fin m → R))
exteriorPower.finBasis_wedge_of_disjoint : ∀ (R : Type u_1) [inst : CommRing R] (m p q : ℕ)
  (s : ↑(Set.powersetCard (Fin m) p)) (t : ↑(Set.powersetCard (Fin m) q)) (h : Disjoint ↑s ↑t),
  ((exteriorPower.wedge R p q) ((exteriorPower.finBasis R m p) s)) ((exteriorPower.finBasis R m q) t) =
    Equiv.Perm.sign (Set.powersetCard.permOfDisjoint h) •
      (exteriorPower.finBasis R m (p + q)) (Set.powersetCard.disjUnion h)
@exteriorPower.map : {R : Type u_1} →
  [inst : CommRing R] →
    (n : ℕ) →
      {M : Type u_2} →
        {N : Type u_3} →
          [inst_1 : AddCommGroup M] →
            [inst_2 : Module R M] →
              [inst_3 : AddCommGroup N] → [inst_4 : Module R N] → (M →ₗ[R] N) → ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[R]^n N)
@exteriorPower.map_comp : ∀ {R : Type u_1} [inst : CommRing R] {n : ℕ} {M : Type u_2} {N : Type u_3} {N' : Type u_4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] [inst_3 : AddCommGroup N] [inst_4 : Module R N]
  [inst_5 : AddCommGroup N'] [inst_6 : Module R N'] (f : M →ₗ[R] N) (g : N →ₗ[R] N'),
  exteriorPower.map n (g ∘ₗ f) = exteriorPower.map n g ∘ₗ exteriorPower.map n f
@LinearMap.det : {M : Type u_1} →
  [inst : AddCommGroup M] → {A : Type u_2} → [inst_1 : CommRing A] → [inst_2 : Module A M] → (M →ₗ[A] M) →* A
exteriorPower.finCoordinates : (R : Type u_1) →
  [inst : CommRing R] → (m n : ℕ) → ↥(⋀[R]^n (Fin m → R)) ≃ₗ[R] ↑(Set.powersetCard (Fin m) n) → R
exteriorPower.coe_wedge : ∀ (R : Type u_1) [inst : CommRing R] {M : Type u_2} [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] (p q : ℕ) (x : ↥(⋀[R]^p M)) (y : ↥(⋀[R]^q M)), ↑(((exteriorPower.wedge R p q) x) y) = ↑x * ↑y
@Matrix.det : {n : Type u_2} → [DecidableEq n] → [Fintype n] → {R : Type u_1} → [CommRing R] → Matrix n n R → R
AlternatingMap : (R : Type u_1) →
  [inst : Semiring R] →
    (M : Type u_2) →
      [inst_1 : AddCommMonoid M] →
        [Module R M] →
          (N : Type u_3) → [inst_3 : AddCommMonoid N] → [Module R N] → Type u_4 → Type (max (max u_2 u_3) u_4)
@LinearEquiv.dualMap : {R : Type u_1} →
  {M₁ : Type u_2} →
    {M₂ : Type u_3} →
      [inst : CommSemiring R] →
        [inst_1 : AddCommMonoid M₁] →
          [inst_2 : Module R M₁] →
            [inst_3 : AddCommMonoid M₂] →
              [inst_4 : Module R M₂] → (M₁ ≃ₗ[R] M₂) → Module.Dual R M₂ ≃ₗ[R] Module.Dual R M₁
@Matrix.transpose_nonsing_inv : ∀ {n : Type u_1} {α : Type u_2} [inst : Fintype n] [inst_1 : DecidableEq n]
  [inst_2 : CommRing α] (A : Matrix n n α), A⁻¹.transpose = A.transpose⁻¹
@Matrix.mul_nonsing_inv : ∀ {n : Type u_1} {α : Type u_2} [inst : Fintype n] [inst_1 : DecidableEq n]
  [inst_2 : CommRing α] (A : Matrix n n α), IsUnit A.det → A * A⁻¹ = 1
@Matrix.nonsing_inv_mul : ∀ {n : Type u_1} {α : Type u_2} [inst : Fintype n] [inst_1 : DecidableEq n]
  [inst_2 : CommRing α] (A : Matrix n n α), IsUnit A.det → A⁻¹ * A = 1
@groupCohomology.cocycles₁ : {k G : Type u_1} →
  [inst : CommRing k] → [inst_1 : Group G] → (A : Rep.{u_2, u_1, u_1} k G) → Submodule k (G → ↑A)
@groupCohomology.mem_cocycles₁_iff : ∀ {k G : Type u_1} [inst : CommRing k] [inst_1 : Group G]
  {A : Rep.{u_2, u_1, u_1} k G} (f : G → ↑A),
  f ∈ groupCohomology.cocycles₁ A ↔ ∀ (g h : G), f (g * h) = (A.ρ g) (f h) + f g
@groupCohomology.IsCocycle₁ : {G : Type u_1} → {A : Type u_2} → [Mul G] → [AddCommGroup A] → [SMul G A] → (G → A) → Prop
@groupCohomology.IsCoboundary₁ : {G : Type u_1} → {A : Type u_2} → [AddCommGroup A] → [SMul G A] → (G → A) → Prop
@groupCohomology.cocyclesOfIsCocycle₁ : {k G A : Type u_1} →
  [inst : CommRing k] →
    [inst_1 : Group G] →
      [inst_2 : AddCommGroup A] →
        [inst_3 : Module k A] →
          [inst_4 : DistribMulAction G A] →
            [inst_5 : SMulCommClass G k A] →
              {f : G → A} → groupCohomology.IsCocycle₁ f → ↥(groupCohomology.cocycles₁ (Rep.ofDistribMulAction k G A))
@groupCohomology.coboundariesOfIsCoboundary₁ : {k G A : Type u_1} →
  [inst : CommRing k] →
    [inst_1 : Group G] →
      [inst_2 : AddCommGroup A] →
        [inst_3 : Module k A] →
          [inst_4 : DistribMulAction G A] →
            [inst_5 : SMulCommClass G k A] →
              {f : G → A} →
                groupCohomology.IsCoboundary₁ f → ↥(groupCohomology.coboundaries₁ (Rep.ofDistribMulAction k G A))
@groupCohomology.H1π : {k G : Type u_1} →
  [inst : CommRing k] →
    [inst_1 : Group G] →
      (A : Rep.{u_1, u_1, u_1} k G) → ModuleCat.of k ↥(groupCohomology.cocycles₁ A) ⟶ groupCohomology.H1 A
@groupCohomology.H1π_eq_iff : ∀ {k G : Type u_1} [inst : CommRing k] [inst_1 : Group G] {A : Rep.{u_1, u_1, u_1} k G}
  (x y : ↥(groupCohomology.cocycles₁ A)),
  (CategoryTheory.ConcreteCategory.hom (groupCohomology.H1π A)) x =
      (CategoryTheory.ConcreteCategory.hom (groupCohomology.H1π A)) y ↔
    ⇑x - ⇑y ∈ groupCohomology.coboundaries₁ A
@groupCohomology.H1_induction_on : ∀ {k G : Type u_1} [inst : CommRing k] [inst_1 : Group G]
  {A : Rep.{u_1, u_1, u_1} k G} {C : ↑(groupCohomology.H1 A) → Prop} (x : ↑(groupCohomology.H1 A)),
  (∀ (x : ↥(groupCohomology.cocycles₁ A)), C ((CategoryTheory.ConcreteCategory.hom (groupCohomology.H1π A)) x)) → C x
@groupCohomology.H1Iso : {k G : Type u_1} →
  [inst : CommRing k] →
    [inst_1 : Group G] →
      (A : Rep.{u_1, u_1, u_1} k G) →
        groupCohomology.H1 A ≅ (groupCohomology.shortComplexH1 A).moduleCatLeftHomologyData.H
Center.Native.Λ : Type
Center.Native.γ : Center.Native.Λ →ₗ[ℤ] ℤ
Center.Native.γ_v₁ : Center.Native.γ Center.Native.v₁ = 1
Center.Native.γ_v₂ : Center.Native.γ Center.Native.v₂ = -1
Center.Native.γ_eγ : Center.Native.γ Center.Native.eγ = 1
Center.Native.γ_homologyRep : ∀ (g : Center.Native.Γ) (x : Center.Native.Λ),
  Center.Native.γ ((↑(Center.Native.homologyRep g)).mulVec x) = Center.Native.γ x
Center.Native.homologyRep : Center.Native.Γ →* GL (Fin 4) ℤ
Center.Native.A₁_pow_three : Center.Native.A₁ ^ 3 = 1
Center.Native.A₂_pow_four : Center.Native.A₂ ^ 4 = 1
Center.Native.A₁_mulVec_v₁ : Matrix.mulVec Center.Native.A₁ Center.Native.v₁ = Center.Native.v₁
Center.Native.A₂_mulVec_v₂ : Matrix.mulVec Center.Native.A₂ Center.Native.v₂ = Center.Native.v₂
Center.Native.FinitePoint.Lattice.kernelCoordinates : ↥Center.Native.γ.ker ≃ₗ[ℤ] Fin 3 → ℤ
Center.Native.FinitePoint.Lattice.kernelMatrix_restriction : ∀ (i : Fin 2) (x : Fin 3 → ℤ),
  Matrix.mulVec (Center.Native.FinitePoint.matrix i) ![0, x 0, x 1, x 2] =
    ![0, (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 0,
      (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 1,
      (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 2]
Center.Native.E : ℕ → Type
@Center.Native.realVec : {n : ℕ} → (Fin n → ℤ) → Center.Native.E n
Center.Native.eγ : Center.Native.Λ
Center.Native.v₁ : Center.Native.Λ
Center.Native.v₂ : Center.Native.Λ
Center.Native.a₁ : Center.Native.Γ
Center.Native.a₂ : Center.Native.Γ
Center.Native.baseAction_injective : Function.Injective ⇑Center.Native.baseAction
Center.Native.DeckGroup : Subgroup (Center.Native.Total 4 ≃ₜ Center.Native.Total 4)
Center.Native.dTrans : Center.Native.Λ → ↥Center.Native.DeckGroup
Center.Native.dLift₁ : ↥Center.Native.DeckGroup
Center.Native.dLift₂ : ↥Center.Native.DeckGroup
@Center.Native.LatticeData.deckGroup_le_affineLift : ∀ {n : ℕ} (D : Center.Native.LatticeData n),
  D.DeckGroup ≤ D.AffineLift
@Center.Native.LatticeData.linRep : {n : ℕ} →
  Center.Native.LatticeData n → Center.Native.Γ →* (Matrix (Fin n) (Fin n) ℤ)ˣ
Center.Native.OpenCenter : Type
Center.Native.openCenterMk : Center.Native.Total 4 → Center.Native.OpenCenter
@Center.Native.LatticeData.deckGroup_smul_def : ∀ {n : ℕ} (D : Center.Native.LatticeData n) (g : ↥D.DeckGroup)
  (p : Center.Native.Total n), g • p = ↑g p
Center.Native.pairIndex : Fin 6 → Fin 4 × Fin 4
Center.Native.wedge2 : Center.Native.M4 → Matrix (Fin 6) (Fin 6) ℤ
Center.Native.V : Type
Center.Native.q : Fin 6 → ℤ
Center.Native.cohomologyRep : Center.Native.Γ →* GL (Fin 4) ℤ
Center.Native.wedge2_invariant_iff : ∀ (z : Fin 6 → ℤ),
  (Center.Native.wedge2 Center.Native.T₁ - 1).mulVec z = 0 ∧ (Center.Native.wedge2 Center.Native.T₂ - 1).mulVec z = 0 ↔
    ∃ a, z = a • Center.Native.q
Center.Native.homologyRep_transpose_mul_cohomologyRep : ∀ (g : Center.Native.Γ),
  (↑(Center.Native.homologyRep g)).transpose * ↑(Center.Native.cohomologyRep g) = 1
Center.Native.M₀ : Center.Native.M4
Center.Native.B₀ : Matrix (Fin 2) (Fin 2) ℤ
Center.Native.B₀_det : Center.Native.B₀.det = 1
Center.Native.M₀_sub_one_sq : (Center.Native.M₀ - 1) * (Center.Native.M₀ - 1) = 0
Center.Native.M₀_sub_one_mulVec : ∀ (x : Center.Native.Λ), Matrix.mulVec (Center.Native.M₀ - 1) x = ![0, 0, x 1, -x 0]
Center.Native.ew : Center.Native.Λ
Center.Native.eδ : Center.Native.Λ
```
