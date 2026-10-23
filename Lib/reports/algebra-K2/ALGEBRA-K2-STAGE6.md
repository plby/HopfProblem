# Projector–exchange core (K2): Stage-6 receipt

Model: Claude Opus 5.5 (claude-opus-5-5), reasoning effort as configured by the seat (high).

## Contract

- Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_PROJECTOR_EXCHANGE_CORE_LEDGER.md`, SHA-256 verified
  before editing: `16f34c35d58f0f896d0c82b554a4273187fd9c2277403e01646967993dfad931` (equals the
  reviewed hash).
- Branch `seat/stage6-algebra-K2`, starting HEAD verified before editing:
  `304a1391c1f813eb9ed630699f5f8b620fae007e` (center/native).
- Active packet N01–N37 (FREE), boundaries B01–B36.  N38–N46 are out of scope (K4) and are not
  implemented; `Center/Native/Algebra/ProjectorExchangeCore.lean` is not created.
- Signature check: every ledger §2 signature of an implemented node is matched, whitespace
  normalised, as the prefix of the implemented declaration (script run per boundary).
- Axiom check: `#print axioms` of every public output of the boundary, each within
  `[propext, Classical.choice, Quot.sound]`; the probes are appended to `Lib/AxiomAudit.lean`.

## Actual supplier signatures

All suppliers are Mathlib declarations.  `lake-manifest.json` and `lean-toolchain` are unchanged
between the frozen HEAD `e001c3bc` and this HEAD `304a1391`, so the pinned Mathlib is the same.
The `#check` of every external API named in the ledger's dependencies (the 108 names of the
ledger's aggregate check) was run against this HEAD with the 23-module import union: exit 0, no
error; the output follows verbatim.

```text
AlgHom.range.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] (φ : A →ₐ[R] B) : Subalgebra R B
Algebra.adjoin.{u, v} (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A] (s : Set A) : Subalgebra R A
Algebra.adjoin_le.{uR, uA} {R : Type uR} {A : Type uA} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A}
  {S : Subalgebra R A} (H : s ⊆ ↑S) : Algebra.adjoin R s ≤ S
Equiv.apply_symm_apply.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) (x : β) : e (e.symm x) = x
Equiv.mk.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (toFun : α → β) (invFun : β → α)
  (left_inv : Function.LeftInverse invFun toFun := by intro;
    first
    | rfl
    | ext <;> rfl)
  (right_inv : Function.RightInverse invFun toFun := by intro;
    first
    | rfl
    | ext <;> rfl) :
  α ≃ β
Equiv.symm_apply_apply.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) (x : α) : e.symm (e x) = x
FreeAlgebra.lift.{u_1, u_2, u_3} (R : Type u_1) {X : Type u_2} [CommSemiring R] {A : Type u_3} [Semiring A]
  [Algebra R A] : (X → A) ≃ (FreeAlgebra R X →ₐ[R] A)
FreeAlgebra.lift_ι_apply.{u_1, u_2, u_3} {R : Type u_1} {X : Type u_2} [CommSemiring R] {A : Type u_3} [Semiring A]
  [Algebra R A] (f : X → A) (x : X) : ((FreeAlgebra.lift R) f) (FreeAlgebra.ι R x) = f x
Ideal.Quotient.mk.{u} {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided] : R →+* R ⧸ I
Int.gcd_eq_gcd_ab (x y : ℤ) : ↑(x.gcd y) = x * x.gcdA y + y * x.gcdB y
Int.isUnit_iff {u : ℤ} : IsUnit u ↔ u = 1 ∨ u = -1
Int.mul_eq_one_iff_eq_one_or_neg_one {u v : ℤ} : u * v = 1 ↔ u = 1 ∧ v = 1 ∨ u = -1 ∧ v = -1
Int.units_eq_one_or (u : ℤˣ) : u = 1 ∨ u = -1
LinearEquiv.conj.{u_12, u_13, u_20, u_21} {R₁' : Type u_12} {R₂' : Type u_13} {M₁' : Type u_20} {M₂' : Type u_21}
  [CommSemiring R₁'] [CommSemiring R₂'] [AddCommMonoid M₁'] [AddCommMonoid M₂'] [Module R₁' M₁'] [Module R₂' M₂']
  {σ₁'₂' : R₁' →+* R₂'} {σ₂'₁' : R₂' →+* R₁'} [RingHomInvPair σ₁'₂' σ₂'₁'] [RingHomInvPair σ₂'₁' σ₁'₂']
  (e : M₁' ≃ₛₗ[σ₁'₂'] M₂') : End R₁' M₁' ≃ₛₗ[σ₁'₂'] End R₂' M₂'
LinearEquiv.finrank_eq.{u, v, w} {R : Type u} {M : Type v} {N : Type w} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (f : M ≃ₗ[R] N) : finrank R M = finrank R N
LinearEquiv.prodComm.{u_3, u_4, u_5} (R : Type u_3) (M : Type u_4) (N : Type u_5) [Semiring R] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] : (M × N) ≃ₗ[R] N × M
LinearEquiv.symm_apply_apply.{u_1, u_6, u_7, u_9} {R : Type u_1} {S : Type u_6} {M : Type u_7} {M₂ : Type u_9}
  [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid M₂] {module_M : Module R M} {module_S_M₂ : Module S M₂}
  {σ : R →+* S} {σ' : S →+* R} {re₁ : RingHomInvPair σ σ'} {re₂ : RingHomInvPair σ' σ} (e : M ≃ₛₗ[σ] M₂) (b : M) :
  e.symm (e b) = b
LinearEquiv.toLinearMap.{u_14, u_15, u_16, u_17} {R : Type u_14} {S : Type u_15} [Semiring R] [Semiring S] {σ : R →+* S}
  {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {M : Type u_16} {M₂ : Type u_17} [AddCommMonoid M]
  [AddCommMonoid M₂] [Module R M] [Module S M₂] (self : M ≃ₛₗ[σ] M₂) : M →ₛₗ[σ] M₂
LinearMap.IsIdempotentElem.ker_eq_range_one_sub.{u_5, u_7} {S : Type u_5} [Semiring S] {E : Type u_7} [AddCommGroup E]
  [Module S E] {p : E →ₗ[S] E} (hp : IsIdempotentElem p) : p.ker = (1 - p).range
LinearMap.IsIdempotentElem.range_eq_ker_one_sub.{u_5, u_7} {S : Type u_5} [Semiring S] {E : Type u_7} [AddCommGroup E]
  [Module S E] {p : E →ₗ[S] E} (hp : IsIdempotentElem p) : p.range = (1 - p).ker
LinearMap.baseChange.{u_1, u_2, u_4, u_5} {R : Type u_1} (A : Type u_2) {M : Type u_4} {N : Type u_5} [CommSemiring R]
  [Semiring A] [Algebra R A] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
  TensorProduct R A M →ₗ[A] TensorProduct R A N
LinearMap.baseChange_mul.{u_1, u_2, u_4} {R : Type u_1} {A : Type u_2} {M : Type u_4} [CommSemiring R] [Semiring A]
  [Algebra R A] [AddCommMonoid M] [Module R M] (f g : End R M) :
  LinearMap.baseChange A (f * g) = LinearMap.baseChange A f * LinearMap.baseChange A g
LinearMap.baseChange_one.{u_1, u_2, u_4} (R : Type u_1) {A : Type u_2} (M : Type u_4) [CommSemiring R] [Semiring A]
  [Algebra R A] [AddCommMonoid M] [Module R M] : LinearMap.baseChange A 1 = 1
LinearMap.baseChange_tmul.{u_1, u_2, u_4, u_5} {R : Type u_1} {A : Type u_2} {M : Type u_4} {N : Type u_5}
  [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (a : A) (x : M) : (LinearMap.baseChange A f) (a ⊗ₜ[R] x) = a ⊗ₜ[R] f x
LinearMap.det_toMatrix.{u_2, u_4, u_5} {M : Type u_2} [AddCommGroup M] {ι : Type u_4} [DecidableEq ι] [Fintype ι]
  {A : Type u_5} [CommRing A] [Module A M] (b : Basis ι A M) (f : M →ₗ[A] M) :
  ((LinearMap.toMatrix b b) f).det = LinearMap.det f
LinearMap.ext.{u_1, u_5, u_8, u_11} {R : Type u_1} {S : Type u_5} {M : Type u_8} {M₃ : Type u_11} [Semiring R]
  [Semiring S] [AddCommMonoid M] [AddCommMonoid M₃] [Module R M] [Module S M₃] {σ : R →+* S} {f g : M →ₛₗ[σ] M₃}
  (h : ∀ (x : M), f x = g x) : f = g
LinearMap.ker.{u_1, u_2, u_5, u_7} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_7} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂} (f : M →ₛₗ[τ₁₂] M₂) :
  Submodule R M
LinearMap.prodMap.{u, v, w, y, z} {R : Type u} {M : Type v} {M₂ : Type w} {M₃ : Type y} {M₄ : Type z} [Semiring R]
  [AddCommMonoid M] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄] [Module R M] [Module R M₂] [Module R M₃]
  [Module R M₄] (f : M →ₗ[R] M₃) (g : M₂ →ₗ[R] M₄) : M × M₂ →ₗ[R] M₃ × M₄
LinearMap.range.{u_1, u_2, u_5, u_6} {R : Type u_1} {R₂ : Type u_2} {M : Type u_5} {M₂ : Type u_6} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {τ₁₂ : R →+* R₂}
  [RingHomSurjective τ₁₂] (f : M →ₛₗ[τ₁₂] M₂) : Submodule R₂ M₂
LinearMap.toMatrixAlgEquiv.{u_1, u_4, u_5} {R : Type u_1} [CommSemiring R] {n : Type u_4} [Fintype n] [DecidableEq n]
  {M₁ : Type u_5} [AddCommMonoid M₁] [Module R M₁] (v₁ : Basis n R M₁) : (M₁ →ₗ[R] M₁) ≃ₐ[R] Matrix n n R
Matrix.aeval_self_charpoly.{u_1, u_4} {R : Type u_1} [CommRing R] {n : Type u_4} [DecidableEq n] [Fintype n]
  (M : Matrix n n R) : (Polynomial.aeval M) M.charpoly = 0
Matrix.charpoly.{u_1, u_4} {R : Type u_1} [CommRing R] {n : Type u_4} [DecidableEq n] [Fintype n] (M : Matrix n n R) :
  Polynomial R
Matrix.det_fin_two.{v} {R : Type v} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0
Matrix.det_neg.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R] (A : Matrix n n R) :
  (-A).det = (-1) ^ Fintype.card n * A.det
Matrix.minpoly_dvd_charpoly.{v, u_1} {n : Type v} [DecidableEq n] [Fintype n] {K : Type u_1} [Field K]
  (M : Matrix n n K) : minpoly K M ∣ M.charpoly
Matrix.mulVec.{v, u_2, u_3} {m : Type u_2} {n : Type u_3} {α : Type v} [NonUnitalNonAssocSemiring α] [Fintype n]
  (M : Matrix m n α) (v : n → α) : m → α
Matrix.mul_fin_two.{u} {α : Type u} [AddCommMonoid α] [Mul α] (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : α) :
  !![a₁₁, a₁₂; a₂₁, a₂₂] * !![b₁₁, b₁₂; b₂₁, b₂₂] =
    !![a₁₁ * b₁₁ + a₁₂ * b₂₁, a₁₁ * b₁₂ + a₁₂ * b₂₂; a₂₁ * b₁₁ + a₂₂ * b₂₁, a₂₁ * b₁₂ + a₂₂ * b₂₂]
Matrix.single.{u_2, u_3, u_7} {m : Type u_2} {n : Type u_3} {α : Type u_7} [DecidableEq m] [DecidableEq n] [Zero α]
  (i : m) (j : n) (a : α) : Matrix m n α
Matrix.single_mul_single_same.{u_1, u_2, u_3, u_7} {l : Type u_1} {m : Type u_2} {n : Type u_3} {α : Type u_7}
  [DecidableEq l] [DecidableEq m] [DecidableEq n] [Fintype m] [NonUnitalNonAssocSemiring α] (c : α) (i : l) (j : m)
  (k : n) (d : α) : Matrix.single i j c * Matrix.single j k d = Matrix.single i k (c * d)
Matrix.toLin'.{u_1, u_4, u_5} {R : Type u_1} [CommSemiring R] {m : Type u_4} {n : Type u_5} [DecidableEq n]
  [Fintype n] : Matrix m n R ≃ₗ[R] (n → R) →ₗ[R] m → R
Matrix.trace.{u_3, u_6} {n : Type u_3} {R : Type u_6} [Fintype n] [AddCommMonoid R] (A : Matrix n n R) : R
ModularGroup.S : Matrix.SpecialLinearGroup (Fin 2) ℤ
ModularGroup.T : Matrix.SpecialLinearGroup (Fin 2) ℤ
ModularGroup.coe_S : ↑ModularGroup.S = !![0, -1; 1, 0]
ModularGroup.coe_T : ↑ModularGroup.T = !![1, 1; 0, 1]
Module.Basis.baseChange.{u_1, u_3, u_5, u_7} {R : Type u_1} {M : Type u_3} {ι : Type u_5} [CommSemiring R]
  [AddCommMonoid M] [Module R M] (S : Type u_7) [Semiring S] [Algebra R S] (b : Basis ι R M) :
  Basis ι S (TensorProduct R S M)
Module.Basis.baseChange_repr_tmul.{u_1, u_3, u_5, u_7} {R : Type u_1} {M : Type u_3} {ι : Type u_5} [CommSemiring R]
  [AddCommMonoid M] [Module R M] (S : Type u_7) [Semiring S] [Algebra R S] (b : Basis ι R M) (x : S) (y : M) (i : ι) :
  ((Basis.baseChange S b).repr (x ⊗ₜ[R] y)) i = (b.repr y) i • x
Module.Basis.equiv.{u_2, u_7, u_10, u_11, u_12} {ι' : Type u_2} {M' : Type u_7} [AddCommMonoid M'] {ι : Type u_10}
  {R : Type u_11} {M : Type u_12} [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M) [Module R M']
  (b' : Basis ι' R M') (e : ι ≃ ι') : M ≃ₗ[R] M'
Module.Basis.equiv_apply.{u_2, u_7, u_10, u_11, u_12} {ι' : Type u_2} {M' : Type u_7} [AddCommMonoid M'] {ι : Type u_10}
  {R : Type u_11} {M : Type u_12} [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M) [Module R M'] (i : ι)
  (b' : Basis ι' R M') (e : ι ≃ ι') : (b.equiv b' e) (b i) = b' (e i)
Module.Basis.ext.{u_10, u_11, u_12, u_13, u_14} {ι : Type u_10} {R : Type u_11} {M : Type u_12} [Semiring R]
  [AddCommMonoid M] [Module R M] (b : Basis ι R M) {R₁ : Type u_13} [Semiring R₁] {σ : R →+* R₁} {M₁ : Type u_14}
  [AddCommMonoid M₁] [Module R₁ M₁] {f₁ f₂ : M →ₛₗ[σ] M₁} (h : ∀ (i : ι), f₁ (b i) = f₂ (b i)) : f₁ = f₂
Module.Basis.exteriorPower.{u_1, u_3, u_5} {R : Type u_1} {M : Type u_3} (n : ℕ) [CommRing R] [AddCommGroup M]
  [Module R M] {I : Type u_5} [LinearOrder I] (b : Basis I R M) : Basis (↑(Set.powersetCard I n)) R ↥(⋀[R]^n M)
Module.Basis.linearIndependent.{u_1, u_3, u_5} {ι : Type u_1} {R : Type u_3} {M : Type u_5} [Semiring R]
  [AddCommMonoid M] [Module R M] (b : Basis ι R M) : LinearIndependent R ⇑b
Module.Basis.ne_zero.{u_1, u_3, u_5} {ι : Type u_1} {R : Type u_3} {M : Type u_5} [Semiring R] [AddCommMonoid M]
  [Module R M] (b : Basis ι R M) [Nontrivial R] (i : ι) : b i ≠ 0
Module.End.baseChangeHom.{u_1, u_2, u_4} (R : Type u_1) (A : Type u_2) (M : Type u_4) [CommSemiring R] [Semiring A]
  [Algebra R A] [AddCommMonoid M] [Module R M] : End R M →ₐ[R] End A (TensorProduct R A M)
Module.End.mul_apply.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [AddCommMonoid M] [Module R M]
  (f g : End R M) (x : M) : (f * g) x = f (g x)
Module.annihilator.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M] [Module R M] : Ideal R
Module.annihilator_eq_bot.{u_4, u_5} {R : Type u_4} {M : Type u_5} [Ring R] [AddCommGroup M] [Module R M] :
  annihilator R M = ⊥ ↔ FaithfulSMul R M
Module.finBasis.{u, v} (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M] [Free R M]
  [StrongRankCondition R] [Module.Finite R M] : Basis (Fin (finrank R M)) R M
Module.finrank.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M] [Module R M] : ℕ
Module.finrank_baseChange.{u, u', v'} {R : Type u} {S : Type u'} {M' : Type v'} [Semiring R] [CommSemiring S]
  [AddCommMonoid M'] [StrongRankCondition R] [StrongRankCondition S] [Module S M'] [Free S M'] [Algebra S R] :
  finrank R (TensorProduct S R M') = finrank S M'
Module.finrank_prod.{u, v, v'} {R : Type u} {M : Type v} {M' : Type v'} [Semiring R] [AddCommMonoid M]
  [AddCommMonoid M'] [Module R M] [Module R M'] [StrongRankCondition R] [Free R M] [Free R M'] [Module.Finite R M]
  [Module.Finite R M'] : finrank R (M × M') = finrank R M + finrank R M'
Module.finrank_self.{u} (R : Type u) [Semiring R] [StrongRankCondition R] : finrank R R = 1
Module.mem_annihilator.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M] {r : R} :
  r ∈ annihilator R M ↔ ∀ (m : M), r • m = 0
Monoid.Coprod.hom_ext.{u_1, u_2, u_5} {M : Type u_1} {N : Type u_2} {P : Type u_5} [MulOneClass M] [MulOneClass N]
  [MulOneClass P] {f g : Monoid.Coprod M N →* P} (h₁ : f.comp Monoid.Coprod.inl = g.comp Monoid.Coprod.inl)
  (h₂ : f.comp Monoid.Coprod.inr = g.comp Monoid.Coprod.inr) : f = g
Monoid.Coprod.inl.{u_1, u_2} {M : Type u_1} {N : Type u_2} [MulOneClass M] [MulOneClass N] : M →* Monoid.Coprod M N
Monoid.Coprod.inr.{u_1, u_2} {M : Type u_1} {N : Type u_2} [MulOneClass M] [MulOneClass N] : N →* Monoid.Coprod M N
Monoid.Coprod.lift.{u_1, u_2, u_3} {M : Type u_1} {N : Type u_2} {P : Type u_3} [MulOneClass M] [MulOneClass N]
  [Monoid P] (f : M →* P) (g : N →* P) : Monoid.Coprod M N →* P
Monoid.CoprodI.NeWord.append.{u_1, u_2} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {i j k l : ι}
  (_w₁ : Monoid.CoprodI.NeWord M i j) (_hne : j ≠ k) (_w₂ : Monoid.CoprodI.NeWord M k l) : Monoid.CoprodI.NeWord M i l
Monoid.CoprodI.NeWord.prod.{u_1, u_2} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {i j : ι}
  (w : Monoid.CoprodI.NeWord M i j) : Monoid.CoprodI M
Monoid.CoprodI.NeWord.singleton.{u_1, u_2} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {i : ι}
  (x : M i) : x ≠ 1 → Monoid.CoprodI.NeWord M i i
Monoid.CoprodI.NeWord.toList_ne_nil.{u_1, u_2} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {i j : ι}
  (w : Monoid.CoprodI.NeWord M i j) : w.toList ≠ []
Monoid.CoprodI.Word.equiv.{u_1, u_2} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] [DecidableEq ι]
  [(i : ι) → DecidableEq (M i)] : Monoid.CoprodI M ≃ Monoid.CoprodI.Word M
Monoid.CoprodI.ext_hom.{u_1, u_2, u_3} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {N : Type u_3}
  [Monoid N] (f g : Monoid.CoprodI M →* N) (h : ∀ (i : ι), f.comp Monoid.CoprodI.of = g.comp Monoid.CoprodI.of) : f = g
Monoid.CoprodI.lift.{u_1, u_2, u_3} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {N : Type u_3}
  [Monoid N] : ((i : ι) → M i →* N) ≃ (Monoid.CoprodI M →* N)
Monoid.CoprodI.lift_of.{u_1, u_2, u_4} {ι : Type u_1} {M : ι → Type u_2} [(i : ι) → Monoid (M i)] {N : Type u_4}
  [Monoid N] (fi : (i : ι) → M i →* N) {i : ι} (m : M i) : (Monoid.CoprodI.lift fi) (Monoid.CoprodI.of m) = (fi i) m
Real.sq_sqrt {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x
RingCon.mk'.{u_1} {R : Type u_1} [NonAssocSemiring R] (c : RingCon R) : R →+* c.Quotient
RingQuot.liftAlgHom.{u_1, u_2, u_3} (S : Type u_1) [CommSemiring S] {A : Type u_2} [Semiring A] [Algebra S A]
  {B : Type u_3} [Semiring B] [Algebra S B] {s : A → A → Prop} :
  { f // ∀ ⦃x y : A⦄, s x y → f x = f y } ≃ (RingQuot s →ₐ[S] B)
RingQuot.mkAlgHom.{u_1, u_2} (S : Type u_1) [CommSemiring S] {A : Type u_2} [Semiring A] [Algebra S A]
  (s : A → A → Prop) : A →ₐ[S] RingQuot s
SpecialLinearGroup.SL2Z_generators : Subgroup.closure {ModularGroup.S, ModularGroup.T} = ⊤
Subalgebra.centralizer.{u, v} (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A] (s : Set A) :
  Subalgebra R A
Subalgebra.mem_centralizer_iff.{u, v} (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A}
  {z : A} : z ∈ Subalgebra.centralizer R s ↔ ∀ g ∈ s, g * z = z * g
Submodule.basisOfPid.{u_2, u_3, u_4} {R : Type u_2} [CommRing R] {M : Type u_3} [AddCommGroup M] [Module R M]
  [IsPrincipalIdealRing R] [IsDomain R] {ι : Type u_4} [Finite ι] (b : Basis ι R M) (N : Submodule R M) :
  (n : ℕ) × Basis (Fin n) R ↥N
Submodule.ker_projection.{u_1, u_2} {R : Type u_1} [Ring R] {E : Type u_2} [AddCommGroup E] [Module R E]
  {p q : Submodule R E} (hpq : IsCompl p q) : (p.projection q hpq).ker = q
Submodule.map.{u_1, u_3, u_5, u_7} {R : Type u_1} {R₂ : Type u_3} {M : Type u_5} {M₂ : Type u_7} [Semiring R]
  [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ₁₂ : R →+* R₂}
  [RingHomSurjective σ₁₂] (f : M →ₛₗ[σ₁₂] M₂) (p : Submodule R M) : Submodule R₂ M₂
Submodule.nonempty_basis_of_pid.{u_2, u_3, u_4} {R : Type u_2} [CommRing R] {M : Type u_3} [AddCommGroup M] [Module R M]
  [IsPrincipalIdealRing R] [IsDomain R] {ι : Type u_4} [Finite ι] (b : Basis ι R M) (N : Submodule R M) :
  ∃ n, Nonempty (Basis (Fin n) R ↥N)
Submodule.prodEquivOfIsCompl.{u_1, u_2} {R : Type u_1} [Ring R] {E : Type u_2} [AddCommGroup E] [Module R E]
  (p q : Submodule R E) (h : IsCompl p q) : (↥p × ↥q) ≃ₗ[R] E
Submodule.projection.{u_1, u_2} {R : Type u_1} [Ring R] {E : Type u_2} [AddCommGroup E] [Module R E]
  (p q : Submodule R E) (hpq : IsCompl p q) : E →ₗ[R] E
Submodule.quotientEquivOfIsCompl.{u_1, u_2} {R : Type u_1} [Ring R] {E : Type u_2} [AddCommGroup E] [Module R E]
  (p q : Submodule R E) (h : IsCompl p q) : (E ⧸ p) ≃ₗ[R] ↥q
Submodule.range_projection.{u_1, u_2} {R : Type u_1} [Ring R] {E : Type u_2} [AddCommGroup E] [Module R E]
  {p q : Submodule R E} (hpq : IsCompl p q) : (p.projection q hpq).range = p
TwoSidedIdeal.span.{u_1} {R : Type u_1} [NonUnitalNonAssocRing R] (s : Set R) : TwoSidedIdeal R
Units.inv.{u} {α : Type u} [Monoid α] (self : αˣ) : α
Units.inv_val.{u} {α : Type u} [Monoid α] (self : αˣ) : self.inv * ↑self = 1
Units.mk.{u} {α : Type u} [Monoid α] (val inv : α) (val_inv : val * inv = 1) (inv_val : inv * val = 1) : αˣ
Units.val.{u} {α : Type u} [Monoid α] (self : αˣ) : α
Units.val_inv.{u} {α : Type u} [Monoid α] (self : αˣ) : ↑self * self.inv = 1
Units.val_pow_eq_pow_val.{u} {α : Type u} [Monoid α] (a : αˣ) (n : ℕ) : ↑(a ^ n) = ↑a ^ n
ZMod : ℕ → Type
ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) (b : ℕ) : ↑a = 0 ↔ ↑b ∣ a
ZMod.lift.{u_2} (n : ℕ) {A : Type u_2} [AddGroup A] : { f // f ↑n = 0 } ≃ (ZMod n →+ A)
exteriorPower.map.{u, u_1, u_2} {R : Type u} [CommRing R] (n : ℕ) {M : Type u_1} {N : Type u_2} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : ↥(⋀[R]^n M) →ₗ[R] ↥(⋀[R]^n N)
exteriorPower.map_apply_ιMulti.{u, u_1, u_2} {R : Type u} [CommRing R] {n : ℕ} {M : Type u_1} {N : Type u_2}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (m : Fin n → M) :
  (exteriorPower.map n f) ((exteriorPower.ιMulti R n) m) = (exteriorPower.ιMulti R n) (⇑f ∘ m)
exteriorPower.ιMulti.{u, u_1} (R : Type u) [CommRing R] (n : ℕ) {M : Type u_1} [AddCommGroup M] [Module R M] :
  M [⋀^Fin n]→ₗ[R] ↥(⋀[R]^n M)
orderOf_eq_of_pow_and_pow_div_prime.{u_1} {G : Type u_1} [Monoid G] {x : G} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1)
  (hd : ∀ (p : ℕ), Nat.Prime p → p ∣ n → x ^ (n / p) ≠ 1) : orderOf x = n
orderOf_eq_zero_iff'.{u_1} {G : Type u_1} [Monoid G] {x : G} : orderOf x = 0 ↔ ∀ (n : ℕ), 0 < n → x ^ n ≠ 1
smul_eq_zero.{u_1, u_3} {R : Type u_1} {M : Type u_3} [Semiring R] [AddCommMonoid M] [Module R M] {r : R} {m : M}
  [IsTorsionFree R M] [IsCancelMulZero R] : r • m = 0 ↔ r = 0 ∨ m = 0
zpow_natCast.{u_1} {G : Type u_1} [DivInvMonoid G] (a : G) (n : ℕ) : a ^ ↑n = a ^ n
zpow_neg.{u_1} {α : Type u_1} [DivisionMonoid α] (a : α) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹
```

No supplier type differs from the frozen record; no Stage-5 return arises from the suppliers.

## Boundaries

### B01 (N01) — `Lib/Algebra/ProjectorExchange/Basic.lean`

- commit: B01 commit (`feat(Lib): projector–exchange pairs`)
- outputs: `Pair`, `complement`, `Primitive`, `IntegralOrientation`, `Pair.mk`, `Pair.P`, `Pair.F`,
  `Pair.P_sq`, `Pair.F_sq`, `Pair.exchange` (10)
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Basic` — exit 0, `Build completed successfully (1844 jobs).`
- axioms: 10 names; 8 none, 2 `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B02 (N02) — `Lib/Algebra/ProjectorExchange/Basic.lean`

- commit: B02 commit (`feat(Lib): complementary idempotents of a projector–exchange pair`)
- outputs (2): `complement_identities`, `complement_range_ker`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Basic` — exit 0, `Build completed successfully (1844 jobs).`
- signatures: ledger §2 records of N02 matched (whitespace normalised)
- axioms: 2 names; 0 none, 2 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B03 (N03) — `Lib/Algebra/ProjectorExchange/Basic.lean`

- commit: B03 commit (`feat(Lib): the exchange isomorphism of a projector–exchange pair`)
- outputs (8): `exchangeEquiv`, `exchangeEquiv_apply`, `exchangeEquiv_symm_apply`, `exchange_coordinates`, `standardPair`, `standardPair_apply`, `P_apply_of_mem`, `P_F_apply_of_mem`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Basic` — exit 0, `Build completed successfully (1844 jobs).`
- signatures: ledger §2 records of N03 matched (whitespace normalised)
- axioms: 8 names; 0 none, 8 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`
- note: helpers `ProjectorExchange.P_apply_of_mem`, `ProjectorExchange.P_F_apply_of_mem` (P fixes its range; P ∘ F kills it), axioms within the standard three

### B04 (N04) — `Lib/Algebra/ProjectorExchange/Basic.lean`

- commit: B04 commit (`feat(Lib): intertwiners and the commutant of a projector–exchange pair`)
- outputs (11): `Intertwines`, `diagonalIntertwiner`, `intertwinerEquiv`, `intertwinerEquiv_symm_apply`, `diagonalIntertwiner_id`, `diagonalIntertwiner_comp`, `commutant`, `commutantEquiv`, `commutantEquiv_symm_apply`, `commutantUnitsEquiv`, `commutantUnitsEquiv_apply`
- helpers (public, mathematics-only Lean details): `diagonalIntertwiner_exchange`, `diagonalIntertwiner_intertwines`, `Intertwines.mapsTo`, `Intertwines.eq_diagonal`, `diagonalIntertwiner_restrict`, `mem_commutant_iff`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Basic` — exit 0, `Build completed successfully (1844 jobs).`
- signatures: ledger §2 records of N04 matched (whitespace normalised)
- axioms (outputs and helpers): 17 names; 0 none, 17 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B05 (N05) — `Lib/Algebra/ProjectorExchange/UniversalAlgebra.lean`

- commit: B05 commit (`feat(Lib): matrix units of a projector–exchange pair`)
- outputs (3): `matrixUnits`, `matrixUnits_mul`, `matrixUnits_sum`
- helpers (public, mathematics-only Lean details): `Pair.P_mul_P`, `Pair.F_mul_F`, `Pair.P_mul_P_mul`, `Pair.F_mul_F_mul`, `Pair.F_mul_P_mul_F`, `Pair.F_mul_P_mul_F_mul`, `Pair.P_mul_F_mul_P`, `Pair.P_mul_F_mul_P_mul`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.UniversalAlgebra` — exit 0, `Build completed successfully (1876 jobs).`
- signatures: ledger §2 records of N05 matched (whitespace normalised)
- axioms (outputs and helpers): 11 names; 6 none, 5 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B06 (N06) — `Lib/Algebra/ProjectorExchange/UniversalAlgebra.lean`

- commit: B06 commit (`feat(Lib): the universal algebra of a projector–exchange pair is M₂(R)`)
- outputs (14): `projectorMatrix`, `exchangeMatrix`, `presentationRel`, `Universal`, `presentationIdeal`, `presentationQuotientEquiv`, `presentationQuotientEquiv_mk`, `universalEquivMatrix`, `universalEquivMatrix_generators`, `evaluation`, `evaluation_apply`, `evaluation_unique`, `evaluation_generators`, `universalEquivMatrix_unique`
- helpers (public, mathematics-only Lean details): `presentationRel_sub_mem`, `mkRingHom_eq_zero_of_mem`, `matrixPair`, `matrixUnits_matrixPair`, `universalPair`, `eq_evaluation`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.UniversalAlgebra` — exit 0, `Build completed successfully (1876 jobs).`
- signatures: ledger §2 records of N06 matched (whitespace normalised)
- axioms (outputs and helpers): 20 names; 0 none, 20 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B07 (N07) — `Lib/Algebra/ProjectorExchange/UniversalAlgebra.lean`

- commit: B07 commit (`feat(Lib): the matrix representation of a projector–exchange pair`)
- outputs (3): `representation`, `representation_range`, `representation_coordinates`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.UniversalAlgebra` — exit 0, `Build completed successfully (1876 jobs).`
- signatures: ledger §2 records of N07 matched (whitespace normalised)
- axioms (outputs and helpers): 3 names; 0 none, 3 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B08 (N08) — `Lib/Algebra/ProjectorExchange/UniversalAlgebra.lean`

- commit: B08 commit (`feat(Lib): kernel and image of the matrix representation of a pair`)
- outputs (6): `representation_kernel`, `representedAlgebraEquiv`, `representedAlgebraEquiv_apply`, `annihilator_eq`, `representation_injective_iff`, `modTwoRepresentedAlgebraEquiv`
- helpers (public, mathematics-only Lean details): `entryReduction`, `entryReduction_surjective`, `ker_representation_eq`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.UniversalAlgebra` — exit 0, `Build completed successfully (1876 jobs).`
- signatures: ledger §2 records of N08 matched (whitespace normalised)
- axioms (outputs and helpers): 9 names; 0 none, 9 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B09 (N09) — `Lib/Algebra/ProjectorExchange/Integral.lean`

- commit: B09 commit (`feat(Lib): integral summands of a projector–exchange pair`)
- outputs (1): `integral_summands`
- helpers (public, mathematics-only Lean details): `summand_free_finite_torsionFree`, `zsmul_eq_quotient_smul`, `summand_free_finite_primitive`, `finrank_eq_two_mul_finrank_range`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Integral` — exit 0, `Build completed successfully (1878 jobs).`
- signatures: ledger §2 records of N09 matched (whitespace normalised)
- axioms (outputs and helpers): 5 names; 0 none, 5 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`
- note: the signature instance on the range of `P` and on `E ⧸ L` is the canonical ℤ-module of an additive group (`AddCommGroup.toIntModule`, `ZSMul.toSMul`); the proofs bridge to the submodule/quotient instances by `convert` with `Subsingleton (Module ℤ _)`

### B10 (N10) — `Lib/Algebra/ProjectorExchange/Integral.lean`

- commit: B10 commit (`feat(Lib): the rank-two integral exchange basis`)
- outputs (5): `exchangeBasis`, `exchangeBasis_apply`, `exchangeBasis_matrices`, `exists_range_basis`, `exchangeBasis_eq_or_neg`
- helpers (public, mathematics-only Lean details): `submoduleBasis`, `submoduleBasis_apply`, `exchangeBasisOf`, `exchangeBasisOf_apply`, `exchangeBasis_action`, `span_basis_eq_range`, `basis_fin_one_eq_or_neg`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Integral` — exit 0, `Build completed successfully (1878 jobs).`
- signatures: ledger §2 records of N10 matched (whitespace normalised)
- axioms (outputs and helpers): 12 names; 0 none, 12 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`
- note: a basis of the range of `P` in the signatures is for the canonical ℤ-module of the additive group; `submoduleBasis` re-reads it for the submodule structure before the exchange isomorphism is applied

### B11 (N11) — `Lib/Algebra/ProjectorExchange/Triangle.lean`

- commit: B11 commit (`feat(Lib): triangle operators of a projector–exchange pair`)
- outputs (6): `coreNilpotent`, `triangleFour`, `triangleThree`, `peripheralEnd`, `coreNilpotent_eq`, `triangle_coordinates`
- helpers (public, mathematics-only Lean details): `F_F_apply`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Triangle` — exit 0, `Build completed successfully (1902 jobs).`
- signatures: ledger §2 records of N11 matched (whitespace normalised)
- axioms (outputs and helpers): 7 names; 2 none, 5 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B12 (N12) — `Lib/Algebra/ProjectorExchange/Triangle.lean`

- commit: B12 commit (`feat(Lib): polynomial identities and units of the triangle operators`)
- outputs (7): `triangle_identities`, `threeUnit`, `fourUnit`, `peripheralUnit`, `triangle_unit_values`, `triangle_square_coordinates`, `triangle_products_coordinates`
- helpers (public, mathematics-only Lean details): `matrixPair_triangle_identities`, `map_triangle`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Triangle` — exit 0, `Build completed successfully (1902 jobs).`
- signatures: ledger §2 records of N12 matched (whitespace normalised)
- axioms (outputs and helpers): 9 names; 0 none, 9 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B13 (N13) — `Lib/Algebra/ProjectorExchange/Triangle.lean`

- commit: B13 commit (`feat(Lib): integer powers of the peripheral unipotent`)
- outputs (1): `peripheral_zpow`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Triangle` — exit 0, `Build completed successfully (1902 jobs).`
- signatures: ledger §2 records of N13 matched (whitespace normalised)
- axioms (outputs and helpers): 1 names; 0 none, 1 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B14 (N14) — `Lib/Algebra/ProjectorExchange/Triangle.lean`

- commit: B14 commit (`feat(Lib): exact finite orders of the triangle operators in rank two`)
- outputs (2): `exact_finite_orders`, `triangle_matrices`
- helpers (public, mathematics-only Lean details): `matrixPair_triangle_matrices`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Triangle` — exit 0, `Build completed successfully (1902 jobs).`
- signatures: ledger §2 records of N14 matched (whitespace normalised)
- axioms (outputs and helpers): 3 names; 0 none, 3 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B15 (N15) — `Lib/Algebra/ProjectorExchange/Triangle.lean`

- commit: B15 commit (`feat(Lib): infinite peripheral order and the framed nilpotent`)
- outputs (3): `peripheral_infinite_order`, `peripheral_basis_powers`, `framed_nilpotent`
- helpers (public, mathematics-only Lean details): `triangleFour_apply_of_mem`, `coreNilpotent_range_ker`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Triangle` — exit 0, `Build completed successfully (1902 jobs).`
- signatures: ledger §2 records of N15 matched (whitespace normalised)
- axioms (outputs and helpers): 5 names; 0 none, 5 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B16 (N16) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B16 commit (`feat(Lib): triangles and framed triangles`)
- outputs (11): `Triangle`, `triangleNilpotent`, `Framed`, `triangleGUnit`, `triangleJUnit`, `Triangle.mk`, `Triangle.G`, `Triangle.J`, `Triangle.G_cube`, `Triangle.J_sq`, `Triangle.nilpotent_sq`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N16 matched (whitespace normalised)
- axioms (outputs and helpers): 11 names; 0 none, 11 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B17 (N17) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B17 commit (`feat(Lib): the framed basis of a triangle and the recovery sign`)
- outputs (5): `framedBasis`, `framedBasis_apply`, `recovery_sign`, `inverse_sign_calculation`, `framed_coefficient_unit`
- helpers (public, mathematics-only Lean details): `complementBasisOf`, `complementBasisOf_apply`, `Triangle.J_injective`, `triangleNilpotent_apply_apply`, `Triangle.G_eq`, `framedBasis_matrices`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N17 matched (whitespace normalised)
- axioms (outputs and helpers): 11 names; 0 none, 11 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B18 (N18) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B18 commit (`feat(Lib): recovering a projector–exchange pair from a framed triangle`)
- outputs (4): `framedRecovery`, `framedRecovery_spec`, `recover_forward`, `recovery_intertwines`
- helpers (public, mathematics-only Lean details): `framed_range_basis`, `toMatrixRingHom`, `toMatrixRingHom_apply`, `toMatrixRingHom_injective`, `pair_relations_of_injective`, `framed_recovery_matrices`, `Pair.eq_of_P_F`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N18 matched (whitespace normalised)
- axioms (outputs and helpers): 11 names; 1 none, 10 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B19 (N19) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B19 commit (`feat(Lib): rational invariants of a triangle on a rank-two lattice`)
- outputs (4): `rationalMatrix`, `rationalMatrix_baseChange`, `triangle_rational_invariants`, `rational_quadratics_irreducible`
- helpers (public, mathematics-only Lean details): `rationalMatrixRingHom`, `rationalMatrixRingHom_apply`, `irreducible_of_natDegree_eq_two`, `fin_two_cayley_hamilton`, `fin_two_scalar_entry`, `fin_two_sq_neg_one`, `fin_two_cube_one`, `fin_two_triangle`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N19 matched (whitespace normalised)
- axioms (outputs and helpers): 12 names; 0 none, 12 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B20 (N20) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B20 commit (`feat(Lib): the primitive kernel of a triangle and basis completion`)
- outputs (1): `primitive_kernel_completion`
- helpers (public, mathematics-only Lean details): `square_zero_rank_two`, `noZeroSMulDivisors_of_injective`, `noZeroSMulDivisors_quotient_ker`, `primitive_ker`, `triangleNilpotent_mul_self`, `rationalMatrix_injective`, `kernel_basis_completion`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N20 matched (whitespace normalised)
- axioms (outputs and helpers): 8 names; 0 none, 8 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B21 (N21) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B21 commit (`feat(Lib): every triangle on a rank-two lattice is framed`)
- outputs (2): `triangle_integral_coefficients`, `automaticPrimitiveSplitting`
- helpers (public, mathematics-only Lean details): `exists_span_singleton_eq`, `isCompl_span_basis_fin_two`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N21 matched (whitespace normalised)
- axioms (outputs and helpers): 4 names; 0 none, 4 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B22 (N22) — `Lib/Algebra/ProjectorExchange/Inverse.lean`

- commit: B22 commit (`feat(Lib): the natural correspondence between pairs and triangles in rank two`)
- outputs (4): `triangleEquiv`, `triangleEquiv_formulas`, `triangleEquiv_intertwines`, `triangle_exact_orders`
- helpers (public, mathematics-only Lean details): `pairTriangle`, `Triangle.eq_of_G_J`, `Intertwines.triangle`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Inverse` — exit 0, `Build completed successfully (1982 jobs).`
- signatures: ledger §2 records of N22 matched (whitespace normalised)
- axioms (outputs and helpers): 7 names; 0 none, 7 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B23 (N23) — `Lib/Algebra/ProjectorExchange/Conjugacy.lean`

- commit: B23 commit (`feat(Lib): integral conjugacy of projector–exchange pairs`)
- outputs (3): `intertwiningIso`, `intertwiningIso_spec`, `exists_intertwiningIso`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Conjugacy` — exit 0, `Build completed successfully (1983 jobs).`
- signatures: ledger §2 records of N23 matched (whitespace normalised)
- axioms (outputs and helpers): 3 names; 0 none, 3 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B24 (N24) — `Lib/Algebra/ProjectorExchange/Conjugacy.lean`

- commit: B24 commit (`feat(Lib): intertwiners of projector–exchange pairs in rank two`)
- outputs (3): `intertwiner_eq_zsmul`, `zsmul_intertwiner_bijective_iff`, `intertwiningIso_eq_pm`
- helpers (public, mathematics-only Lean details): `commute_pair_eq_zsmul`, `zsmul_linearMap_apply`, `zsmul_left_injective_of_free`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Conjugacy` — exit 0, `Build completed successfully (1983 jobs).`
- signatures: ledger §2 records of N24 matched (whitespace normalised)
- axioms (outputs and helpers): 6 names; 0 none, 6 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B25 (N25) — `Lib/Algebra/ProjectorExchange/Conjugacy.lean`

- commit: B25 commit (`feat(Lib): orientation signs and oriented conjugacy of pairs`)
- outputs (6): `basisVolume`, `orientationSign`, `PreservesOrientation`, `orientationSign_independent`, `oriented_conjugacy`, `neg_intertwiner_det`
- helpers (public, mathematics-only Lean details): `ιMulti_neg_neg`, `ιMulti_snd_neg`, `exists_eq_zsmul_basisVolume`, `orientation_repr_basisVolume`, `basisVolume_exchangeBasis`, `map_basisVolume`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Conjugacy` — exit 0, `Build completed successfully (1983 jobs).`
- signatures: ledger §2 records of N25 matched (whitespace normalised)
- axioms (outputs and helpers): 12 names; 0 none, 12 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B26 (N26) — `Lib/Algebra/ProjectorExchange/Conjugacy.lean`

- commit: B26 commit (`feat(Lib): both orientation classes of pairs occur`)
- outputs (4): `coordinatePair`, `reversePair`, `orientation_reversal_matrices`, `both_orientation_signs`
- helpers (public, mathematics-only Lean details): `ringHomPair`, `toLinRingHom`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Conjugacy` — exit 0, `Build completed successfully (1983 jobs).`
- signatures: ledger §2 records of N26 matched (whitespace normalised)
- axioms (outputs and helpers): 6 names; 0 none, 6 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B27 (N27) — `Lib/Algebra/ProjectorExchange/GroupImage.lean`

- commit: B27 commit (`feat(Lib): the triangle representation of the free product of orders three and four`)
- outputs (11): `CyclicFactors`, `CoreGroup`, `generatorThree`, `generatorFour`, `peripheralWord`, `triangleRepresentation`, `triangleRepresentation_generators`, `triangleRepresentation_unique`, `triangleRepresentation_orders_det`, `coreGroupEquivCoprod`, `coreGroupEquivCoprod_generators`
- helpers (public, mathematics-only Lean details): `pow_mod_of_pow_eq_one`, `cyclicHom`, `cyclicHom_generator`, `cyclic_hom_ext`, `threeUnit_pow`, `fourUnit_pow`, `triangleFactorHom`, `coreGroup_hom_ext`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.GroupImage` — exit 0, `Build completed successfully (1908 jobs).`
- signatures: ledger §2 records of N27 matched (whitespace normalised)
- axioms (outputs and helpers): 19 names; 1 none, 18 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B28 (N28) — `Lib/Algebra/ProjectorExchange/GroupImage.lean`

- commit: B28 commit (`feat(Lib): the triangle representation has image SL₂(ℤ)`)
- outputs (4): `coordinateRepresentation`, `coordinateRepresentation_apply`, `coordinateRepresentation_generators`, `range_eq_specialLinear`
- helpers (public, mathematics-only Lean details): `triangleRepresentation_det`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.GroupImage` — exit 0, `Build completed successfully (1908 jobs).`
- signatures: ledger §2 records of N28 matched (whitespace normalised)
- axioms (outputs and helpers): 5 names; 0 none, 5 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B29 (N29) — `Lib/Algebra/ProjectorExchange/GroupImage.lean`

- commit: B29 commit (`feat(Lib): a nontrivial word in the kernel of every triangle representation`)
- outputs (3): `killedWord`, `killedWord_ne_one`, `killedWord_mem_kernel`
- helpers (public, mathematics-only Lean details): `permThree`, `permFour`, `permThree_pow`, `permFour_pow`, `permRepresentation`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.GroupImage` — exit 0, `Build completed successfully (1908 jobs).`
- signatures: ledger §2 records of N29 matched (whitespace normalised)
- axioms (outputs and helpers): 8 names; 0 none, 8 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B30 (N30) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B30 commit (`feat(Lib): rank restrictions for the nilpotent of a pair`)
- outputs (5): `nilpotent_range_ker`, `nilpotentRestrictionEquiv`, `nilpotentRestrictionEquiv_apply`, `rank_obstruction`, `rank_two_nilpotent_not_rank_one`
- helpers (public, mathematics-only Lean details): `finrank_map_equiv`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N30 matched (whitespace normalised)
- axioms (outputs and helpers): 6 names; 0 none, 6 within `[propext, Classical.choice, Quot.sound]`
- module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`

### B31 (N31) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B31 commit (`feat(Lib): the universal square of the exchange element`)
- outputs (7): `mapPair`, `exchange_square`, `mapPair_four`, `conjugatePair`, `baseChangePair`, `conjugatePair_four`, `baseChangePair_four`
- helpers (public, mathematics-only Lean details): `conjRingHom`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N31 matched (whitespace normalised)
- axioms (outputs and helpers): 8 names; 0 none, 8 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B32 (N32) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B32 commit (`feat(Lib): exclusion of conjugates by a vector with 2 v ≠ 0`)
- outputs (1): `not_conjugate_of_two_smul_ne_zero`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N32 matched (whitespace normalised)
- axioms (outputs and helpers): 1 names; 0 none, 1 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B33 (N33) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B33 commit (`feat(Lib): eigenvector obstruction and scalar extension`)
- outputs (6): `eigenvector_obstruction`, `two_smul_ne_zero_of_injective`, `two_smul_ne_zero_of_torsionFree`, `two_smul_ne_zero_of_field`, `lattice_baseChange_injective`, `scalarExtension_obstruction`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N33 matched (whitespace normalised)
- axioms (outputs and helpers): 6 names; 0 none, 6 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B34 (N34) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B34 commit (`feat(Lib): even-rank examples and the trivial-summand obstruction`)
- outputs (3): `rank_four_example`, `enlargedFour`, `trivial_summand_obstruction`
- helpers (public, mathematics-only Lean details): `enlargedFour_sq_apply`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N34 matched (whitespace normalised)
- axioms (outputs and helpers): 4 names; 0 none, 4 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B35 (N35) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B35 commit (`feat(Lib): the characteristic-two collapse of the triangle orders`)
- outputs (1): `characteristic_two_squares`
- helpers (public, mathematics-only Lean details): `zmod_two_neg_eq`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N35 matched (whitespace normalised)
- axioms (outputs and helpers): 2 names; 0 none, 2 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`

### B36 (N36 N37) — `Lib/Algebra/ProjectorExchange/Obstruction.lean`

- commit: B36 commit (`feat(Lib): local orders do not force the triangle relations`)
- outputs (4): `orderOnlyG`, `orderOnlyJ`, `local_orders_counterexample`, `counterexample_eigenvalues`
- helpers (public, mathematics-only Lean details): `orderOnlyG_cube`, `orderOnlyJ_sq`, `pos_matrix_pow`, `counterexample_eigenvector`
- focused check: `lake.sh build Lib.Algebra.ProjectorExchange.Obstruction` — exit 0, `Build completed successfully (2442 jobs).`
- signatures: ledger §2 records of N36 N37 matched (whitespace normalised)
- axioms (outputs and helpers): 8 names; 0 none, 8 within `[propext, Classical.choice, Quot.sound]`
- probes appended to `Lib/AxiomAudit.lean`
- note: N37 is the export manifest: no declaration of its own; every public output of N01–N36 is in the modules above

## Commits

The boundary sections above name each commit by its subject; the hashes on branch
`seat/stage6-algebra-K2` (base `304a1391`) are:

| Boundary | Nodes | Commit | Subject |
|---|---|---|---|
| B01 | N01 | `eafe3c53` | feat(Lib): projector–exchange pairs |
| B02 | N02 | `49881c7c` | feat(Lib): complementary idempotents of a projector–exchange pair |
| B03 | N03 | `1f7d5ca1` | feat(Lib): the exchange isomorphism of a projector–exchange pair |
| B04 | N04 | `afb1ecbf` | feat(Lib): intertwiners and the commutant of a projector–exchange pair |
| B05 | N05 | `fc6d2719` | feat(Lib): matrix units of a projector–exchange pair |
| B06 | N06 | `a934a20d` | feat(Lib): the universal algebra of a projector–exchange pair is M₂(R) |
| B07 | N07 | `7df8fc14` | feat(Lib): the matrix representation of a projector–exchange pair |
| B08 | N08 | `24366c5e` | feat(Lib): kernel and image of the matrix representation of a pair |
| B09 | N09 | `ffaf1843` | feat(Lib): integral summands of a projector–exchange pair |
| B10 | N10 | `a696d1b4` | feat(Lib): the rank-two integral exchange basis |
| B11 | N11 | `39fdafc2` | feat(Lib): triangle operators of a projector–exchange pair |
| B12 | N12 | `79d758d8` | feat(Lib): polynomial identities and units of the triangle operators |
| B13 | N13 | `780a799f` | feat(Lib): integer powers of the peripheral unipotent |
| B14 | N14 | `7861dc23` | feat(Lib): exact finite orders of the triangle operators in rank two |
| B15 | N15 | `dc7d4b57` | feat(Lib): infinite peripheral order and the framed nilpotent |
| B16 | N16 | `d82c63bd` | feat(Lib): triangles and framed triangles |
| B17 | N17 | `42528447` | feat(Lib): the framed basis of a triangle and the recovery sign |
| B18 | N18 | `bd5cbb30` | feat(Lib): recovering a projector–exchange pair from a framed triangle |
| B19 | N19 | `d16724c7` | feat(Lib): rational invariants of a triangle on a rank-two lattice |
| B20 | N20 | `d2e8ecdf` | feat(Lib): the primitive kernel of a triangle and basis completion |
| B21 | N21 | `48f2d355` | feat(Lib): every triangle on a rank-two lattice is framed |
| B22 | N22 | `5a48f585` | feat(Lib): the natural correspondence between pairs and triangles in rank two |
| B23 | N23 | `756bdcc4` | feat(Lib): integral conjugacy of projector–exchange pairs |
| B24 | N24 | `4bb2649d` | feat(Lib): intertwiners of projector–exchange pairs in rank two |
| B25 | N25 | `887104f4` | feat(Lib): orientation signs and oriented conjugacy of pairs |
| B26 | N26 | `d8a241d0` | feat(Lib): both orientation classes of pairs occur |
| B27 | N27 | `dc891563` | feat(Lib): the triangle representation of the free product of orders three and four |
| B28 | N28 | `035338c9` | feat(Lib): the triangle representation has image SL₂(ℤ) |
| B29 | N29 | `f676f2fb` | feat(Lib): a nontrivial word in the kernel of every triangle representation |
| B30 | N30 | `b7e68717` | feat(Lib): rank restrictions for the nilpotent of a pair |
| B31 | N31 | `d227401e` | feat(Lib): the universal square of the exchange element |
| B32 | N32 | `a6021c9a` | feat(Lib): exclusion of conjugates by a vector with 2 v ≠ 0 |
| B33 | N33 | `a55611e4` | feat(Lib): eigenvector obstruction and scalar extension |
| B34 | N34 | `44cd2705` | feat(Lib): even-rank examples and the trivial-summand obstruction |
| B35 | N35 | `e5affa97` | feat(Lib): the characteristic-two collapse of the triangle orders |
| B36 | N36, N37 | `a496bfd1` | feat(Lib): local orders do not force the triangle relations |

## Returns and supplier waits

None.  No node was returned to Stage 5 or to Stages 1–3, and no supplier wait occurred: all 37
active nodes N01–N37 (36 boundaries, 172 public outputs) are implemented with their recorded
signatures.  N38–N46 (K4) were not touched and `Center/Native/Algebra/ProjectorExchangeCore.lean`
was not created.

## Final checks (head of the boundary commits, `a496bfd1`)

- `sigcheck.py all` (every §2 signature of N01–N36, whitespace normalised, as the prefix of the
  implemented declaration; representation blocks compared) → `mismatches: 0`.
- manifest: `#check @` of all 172 public outputs of the §3 table with
  `import Lib.Algebra.ProjectorExchange.Obstruction` → exit 0, no error.
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9925 jobs).`
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9642 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `lake.sh env lean Lib/AxiomAudit.lean` → exit 0; `#print axioms` lines: 3700 ×
  `[propext, Classical.choice, Quot.sound]`, 155 × `[propext, Quot.sound]`, 40 × `[propext]`,
  1 × `[Quot.sound]`, 38 × no axioms, 0 `sorryAx`.  Every probe of this packet is within
  `[propext, Classical.choice, Quot.sound]`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps (`.lean` files): `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/`
  importing Hopf/Center: none; `Center/` importing Hopf: none.  The eight new files import only
  `Lib.Algebra.ProjectorExchange.*` and Mathlib and name no project constant; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in them.
- `git diff --check 304a1391 HEAD` → no output.

## Native-only closure

- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Shared.Proof.LCP`
  → `closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Shared.Proof.LCP`
- same with prefix `Hopf` → `closure of Center.Native.mathoverflow_1973_of_native: 103200 constants, 0 from modules with prefix Hopf`

## For the owner

The frozen integral signatures elaborate `Module ℤ ↥(submodule)` and `SMul ℤ (E ⧸ L)` with the
canonical integer structure of the additive group (`AddCommGroup.toIntModule`, `ZSMul.toSMul`),
not the submodule/quotient structures; e.g. `Basis (Fin 1) ℤ (LinearMap.range s.P)`, `Primitive`
and `IntegralOrientation` are stated for that structure.  This is not a mismatch (the two
structures are equal, `Module ℤ` being a subsingleton) and needed no return; the proofs bridge it
with `submoduleBasis`, `zsmul_eq_quotient_smul` and `convert`.  Downstream consumers (K4's
N38–N46) meet the same diamond and can reuse these bridges.

Model: Claude Opus 5.5 (claude-opus-5-5); B01–B08 by the first seat, B09–B36 by a fresh seat
continuing from `PROGRESS.md` (reasoning effort as configured by the seat).

## Review fixes (2026-10-23)

Fixes of the findings F1–F8 of the zero-context review
`/home/goblin/s6-notes/review/stage6-algebra-K2-FABLE-REVIEW.md` (verdict MERGEABLE WITH FIXES),
by a fresh fix seat (Claude Opus 5.5).  No recorded signature changed; review §6 is not acted on.

### F2 — unused hypotheses of `intertwiner_eq_zsmul` (N24)

The `set_option linter.unusedVariables false in` before `intertwiner_eq_zsmul` is removed; the
recorded statement is unchanged, so the build now shows the linter warning
`Conjugacy.lean: Variable name hE' is not explicitly referenced` on purpose (the warning is the
record).  The proof uses only `[Module.Free ℤ E']` (through `zsmul_left_injective_of_free`).

For the ledger: N24 `intertwiner_eq_zsmul` does not use `hE' : Module.finrank ℤ E' = 2` nor
`[Module.Finite ℤ E']`; the K4 ledger may quote the theorem without both hypotheses (Stage 1–3
amendment candidate of P018a).

### F3 — one pair-transport helper, one matrix ring map

- `ringHomPair` (Conjugacy.lean) duplicated the recorded output `mapPair` (N31), whose recorded
  destination `Obstruction.lean` imports `Conjugacy.lean`, so Conjugacy cannot use it.  Instead of
  an alias, the two uses in Conjugacy (`coordinatePair`'s relation fields and the pair `s` in
  `both_orientation_signs`) are restated through the earlier helper `pair_relations_of_injective`
  (Inverse.lean) along the injective matrix ring map `toMatrixRingHom`; the representation data
  `P := Matrix.toLin' (projectorMatrix R)`, `F := Matrix.toLin' (exchangeMatrix R)` is unchanged.
  `mapPair` is now the only pair-transport construction.
- `toLinRingHom` (Conjugacy.lean, the matrix-to-endomorphism ring map, i.e.
  `(Matrix.toLinAlgEquiv b).toRingEquiv.toRingHom`) is no longer needed and is deleted.
- `toMatrixRingHom`, `toMatrixRingHom_apply`, `toMatrixRingHom_injective` move unchanged from
  Inverse.lean to Triangle.lean before `triangle_matrices`, which used to rebuild the same ring
  map inline and now uses the helper.
- Deleted (branch-only helpers, never landed in center/native; coordinator ruling): `ringHomPair`
  (replaced by `pair_relations_of_injective`/`mapPair`), `toLinRingHom` (replaced by
  `toMatrixRingHom` + `pair_relations_of_injective`).  Their four probe lines in
  `Lib/AxiomAudit.lean` (added on this branch) are removed with them.

### F4 — Mathlib originals

- Conjugacy.lean `zsmul_linearMap_apply`: NOT replaceable.  In the recorded context
  `[AddCommGroup M] [Module ℤ M]`, `k • f` for `f : M →ₗ[ℤ] N` elaborates with the group integer
  multiplication `ZSMul.toSMul` of the linear maps, not `LinearMap.instSMul`, so
  `LinearMap.smul_apply` does not rewrite (tried: `exact?` and `simp` fail; replacing it in the
  five uses breaks them).  Kept as a `private` theorem whose docstring names the Mathlib twin; its
  probe lines in `Lib/AxiomAudit.lean` are removed (a private name cannot be probed from there).
- GroupImage.lean `pow_mod_of_pow_eq_one` = Mathlib `pow_eq_pow_mod` (reversed): deleted
  (branch-only helper, replaced by the Mathlib original); `cyclicHom` rewrites with
  `← pow_eq_pow_mod _ hg`; probe lines removed.
- Integral.lean, proof of `summand_free_finite_torsionFree` (the hand-rolled pull-back of
  torsion-freeness along the injective map into coordinates): `Function.Injective.noZeroSMulDivisors`
  needs `NoZeroSMulDivisors R` on the target (`ι →₀ R` or `ι → R`), which no module of the frozen
  Integral import profile provides (Mathlib now carries `Module.IsTorsionFree` there;
  `NoZeroSMulDivisors` is deprecated in its favour).  The five-line coordinate computation is
  replaced by Mathlib's `smul_eq_zero_iff_right` on the torsion-free target (two lines).
- Inverse.lean `noZeroSMulDivisors_of_injective`: same situation (no `NoZeroSMulDivisors` on the
  free target under the frozen profile); its proof is now the same two-line
  `smul_eq_zero_iff_right` argument instead of the coordinate computation through a chosen basis.
- Inverse.lean `irreducible_of_natDegree_eq_two`: profile-forced duplicate of Mathlib
  `Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three`
  (`Mathlib/Algebra/Polynomial/SpecificDegree.lean`, outside the frozen N19 import profile); kept.
- Obstruction.lean `finrank_map_equiv` = Mathlib `LinearEquiv.finrank_map_eq`: deleted
  (branch-only helper, replaced by the Mathlib original); the one use in
  `rank_two_nilpotent_not_rank_one` bridges the integer-module diamond of the submodules with
  `convert … using 2 <;> exact Subsingleton.elim _ _` (the F7 recipe); probe lines removed.

### F5 — proof devices made `private`

Made `private` (proof devices used only in their own file, not in the review's reusable list):
`orderOnlyG_cube`, `orderOnlyJ_sq`, `pos_matrix_pow`, `counterexample_eigenvector`,
`enlargedFour_sq_apply` (Obstruction.lean); `fin_two_scalar_entry` (Inverse.lean);
`Pair.P_mul_P_mul`, `Pair.F_mul_F_mul`, `Pair.F_mul_P_mul_F`, `Pair.F_mul_P_mul_F_mul`,
`Pair.P_mul_F_mul_P_mul` (UniversalAlgebra.lean, the word lemmas of `matrixUnits_mul`);
`permThree`, `permFour`, `permThree_pow`, `permFour_pow`, `permRepresentation`
(GroupImage.lean, the permutation witness of F1); and, under F4, `zsmul_linearMap_apply`
(Conjugacy.lean).  `Pair.P_mul_P`, `Pair.F_mul_F`, `Pair.P_mul_F_mul_P` stay public: other packet
files use them.  The probe lines of the privatised names are removed from `Lib/AxiomAudit.lean`
(a private name cannot be probed there); their axioms are covered by the probes of the public
outputs whose proofs use them.

Note for the coordinator: the ledger's per-node `visibility` fields say "no private
declarations"; this is read as a statement about the recorded outputs (all 172 stay public with
byte-identical statements), as the brief and review F5 direct.

Helper table — the public helpers that remain (beyond the 172 outputs), with the reason each stays
public:

| Helper | File | Reason |
|---|---|---|
| `P_apply_of_mem` | Basic.lean | consumed by Integral.lean, Obstruction.lean, Triangle.lean |
| `P_F_apply_of_mem` | Basic.lean | consumed by Integral.lean, Triangle.lean |
| `diagonalIntertwiner_exchange` | Basic.lean | API of the recorded `diagonalIntertwiner` (N04) |
| `diagonalIntertwiner_intertwines` | Basic.lean | API of the recorded `diagonalIntertwiner` (N04) |
| `Intertwines.mapsTo` | Basic.lean | API of the recorded `Intertwines` (N04) |
| `Intertwines.eq_diagonal` | Basic.lean | API of the recorded `Intertwines` (N04) |
| `diagonalIntertwiner_restrict` | Basic.lean | API of the recorded `diagonalIntertwiner` (N04) |
| `mem_commutant_iff` | Basic.lean | membership lemma of the recorded `commutant` (N04) |
| `commute_pair_eq_zsmul` | Conjugacy.lean | P018a for endomorphisms; general statement a consumer may quote |
| `zsmul_left_injective_of_free` | Conjugacy.lean | consumed by Obstruction.lean |
| `ιMulti_neg_neg` | Conjugacy.lean | reusable (review F5 list) |
| `ιMulti_snd_neg` | Conjugacy.lean | exterior-square sign rule, companion of `ιMulti_neg_neg`; carries the P020 sign flip |
| `exists_eq_zsmul_basisVolume` | Conjugacy.lean | reusable (review F5 list) |
| `orientation_repr_basisVolume` | Conjugacy.lean | reusable (review F5 list) |
| `basisVolume_exchangeBasis` | Conjugacy.lean | generator independence of the recorded `basisVolume` of an exchange basis (P019) |
| `map_basisVolume` | Conjugacy.lean | reusable (review F5 list) |
| `cyclicHom` | GroupImage.lean | reusable (review F5 list) |
| `cyclicHom_generator` | GroupImage.lean | API of the reusable `cyclicHom` |
| `cyclic_hom_ext` | GroupImage.lean | reusable (review F5 list) |
| `threeUnit_pow` | GroupImage.lean | API of the recorded unit `threeUnit` (N12) |
| `fourUnit_pow` | GroupImage.lean | API of the recorded unit `fourUnit` (N12) |
| `triangleFactorHom` | GroupImage.lean | occurs in the exposed body of the recorded `triangleRepresentation` |
| `coreGroup_hom_ext` | GroupImage.lean | reusable (review F5 list) |
| `triangleRepresentation_det` | GroupImage.lean | determinant-one statement of the recorded `triangleRepresentation` (P021) |
| `summand_free_finite_torsionFree` | Integral.lean | reusable (review F5 list) |
| `zsmul_eq_quotient_smul` | Integral.lean | reusable (review F5 list); consumed by Inverse.lean |
| `summand_free_finite_primitive` | Integral.lean | consumed by Inverse.lean |
| `finrank_eq_two_mul_finrank_range` | Integral.lean | reusable (review F5 list) |
| `submoduleBasis` | Integral.lean | reusable (review F5 list); consumed by Inverse.lean |
| `submoduleBasis_apply` | Integral.lean | `rfl` API of the public `submoduleBasis` (review F6: keep) |
| `exchangeBasisOf` | Integral.lean | reusable (review F5 list) |
| `exchangeBasisOf_apply` | Integral.lean | API of the reusable `exchangeBasisOf` |
| `exchangeBasis_action` | Integral.lean | consumed by Conjugacy.lean |
| `span_basis_eq_range` | Integral.lean | consumed by Triangle.lean |
| `basis_fin_one_eq_or_neg` | Integral.lean | reusable (review F5 list) |
| `complementBasisOf` | Inverse.lean | reusable (review F5 list) |
| `complementBasisOf_apply` | Inverse.lean | API of the reusable `complementBasisOf` |
| `Triangle.J_injective` | Inverse.lean | API of the recorded structure `Triangle` |
| `triangleNilpotent_apply_apply` | Inverse.lean | API of the recorded `triangleNilpotent` |
| `Triangle.G_eq` | Inverse.lean | API of the recorded structure `Triangle` (`G = (1 + N)(-J)`) |
| `framedBasis_matrices` | Inverse.lean | the textbook display (20) for the recorded `framedBasis` |
| `framed_range_basis` | Inverse.lean | referenced in the exposed body of the recorded `framedRecovery` |
| `pair_relations_of_injective` | Inverse.lean | reusable (review F5 list); consumed by Conjugacy.lean |
| `framed_recovery_matrices` | Inverse.lean | referenced in the exposed body of the recorded `framedRecovery` |
| `Pair.eq_of_P_F` | Inverse.lean | extensionality of the recorded structure `Pair` |
| `rationalMatrixRingHom` | Inverse.lean | ring-map form of the recorded `rationalMatrix` |
| `rationalMatrixRingHom_apply` | Inverse.lean | API of `rationalMatrixRingHom` |
| `irreducible_of_natDegree_eq_two` | Inverse.lean | profile-forced twin of a Mathlib lemma (F4); general |
| `fin_two_cayley_hamilton` | Inverse.lean | general 2×2 matrix fact (P016) |
| `fin_two_sq_neg_one` | Inverse.lean | general 2×2 matrix fact (P016) |
| `fin_two_cube_one` | Inverse.lean | general 2×2 matrix fact (P016) |
| `fin_two_triangle` | Inverse.lean | the matrix statement of P016 |
| `square_zero_rank_two` | Inverse.lean | reusable (review F5 list) |
| `noZeroSMulDivisors_of_injective` | Inverse.lean | general torsion-freeness fact |
| `noZeroSMulDivisors_quotient_ker` | Inverse.lean | general torsion-freeness fact |
| `primitive_ker` | Inverse.lean | reusable (review F5 list) |
| `triangleNilpotent_mul_self` | Inverse.lean | API of the recorded `triangleNilpotent` |
| `rationalMatrix_injective` | Inverse.lean | API of the recorded `rationalMatrix` |
| `kernel_basis_completion` | Inverse.lean | reusable (review F5 list) |
| `exists_span_singleton_eq` | Inverse.lean | reusable (review F5 list) |
| `isCompl_span_basis_fin_two` | Inverse.lean | reusable (review F5 list) |
| `pairTriangle` | Inverse.lean | the `toFun` of the recorded `triangleEquiv` (exposed body) |
| `Triangle.eq_of_G_J` | Inverse.lean | extensionality of the recorded structure `Triangle` |
| `Intertwines.triangle` | Inverse.lean | consumed by GroupImage.lean, Obstruction.lean, Triangle.lean |
| `conjRingHom` | Obstruction.lean | reusable (review F5 list) |
| `zmod_two_neg_eq` | Obstruction.lean | general characteristic-two fact (P026) |
| `F_F_apply` | Triangle.lean | consumed by Obstruction.lean |
| `matrixPair_triangle_identities` | Triangle.lean | N12 identities for the standard matrix pair, the transport source (F8) |
| `map_triangle` | Triangle.lean | consumed by Inverse.lean |
| `matrixPair_triangle_matrices` | Triangle.lean | consumed by Inverse.lean |
| `toMatrixRingHom` | Triangle.lean | consumed by Conjugacy.lean, Inverse.lean |
| `toMatrixRingHom_apply` | Triangle.lean | consumed by Conjugacy.lean, Inverse.lean |
| `toMatrixRingHom_injective` | Triangle.lean | consumed by Conjugacy.lean, Inverse.lean |
| `triangleFour_apply_of_mem` | Triangle.lean | API of the recorded `triangleFour` |
| `coreNilpotent_range_ker` | Triangle.lean | consumed by Obstruction.lean |
| `Pair.P_mul_P` | UniversalAlgebra.lean | consumed by Obstruction.lean, Inverse.lean |
| `Pair.F_mul_F` | UniversalAlgebra.lean | consumed by Obstruction.lean |
| `Pair.P_mul_F_mul_P` | UniversalAlgebra.lean | consumed by Triangle.lean |
| `presentationRel_sub_mem` | UniversalAlgebra.lean | API of the recorded `presentationRel`/`presentationIdeal` (N06) |
| `mkRingHom_eq_zero_of_mem` | UniversalAlgebra.lean | API of the recorded `presentationIdeal` (N06) |
| `matrixPair` | UniversalAlgebra.lean | consumed by Conjugacy.lean, Inverse.lean, Triangle.lean |
| `matrixUnits_matrixPair` | UniversalAlgebra.lean | the recorded `matrixUnits` of the standard matrix pair |
| `universalPair` | UniversalAlgebra.lean | occurs in the exposed body of the recorded `universalEquivMatrix` |
| `eq_evaluation` | UniversalAlgebra.lean | uniqueness of evaluation (P007: an algebra map out of M₂(R) is fixed by p and f) |
| `entryReduction` | UniversalAlgebra.lean | occurs in the exposed body of the recorded `representedAlgebraEquiv` |
| `entryReduction_surjective` | UniversalAlgebra.lean | occurs in the exposed body of the recorded `representedAlgebraEquiv` |
| `ker_representation_eq` | UniversalAlgebra.lean | occurs in the exposed body of the recorded `representedAlgebraEquiv` |

### F6 — `orientationSign_reversePair`

New public helper in Conjugacy.lean (where `reversePair` lives), the P020 mechanism formerly
proved as a local `have` inside `both_orientation_signs`:

```lean
theorem orientationSign_reversePair {E : Type v} [AddCommGroup E] [Module ℤ E]
    (o : IntegralOrientation E) (s : Pair (Module.End ℤ E))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    orientationSign o (reversePair s) b = -orientationSign o s b
```

`both_orientation_signs` now uses it; probe appended to `Lib/AxiomAudit.lean`; axioms
`[propext, Classical.choice, Quot.sound]`.  For the K4 ledger: this is the statement to quote for
"conjugation by `D` flips `ε`".

### F1 — deviation: the permutation witness for `killedWord_ne_one` (N29)

Deviation from the recorded route.  Ledger N29 cites T P021 (lines 459–486) and the reduced-word
model of the free product (`Monoid.CoprodI.Word.equiv`, `NeWord.toList_ne_nil`,
`NeWord.singleton`, `NeWord.append`, `NeWord.prod`).  The implementation (B29, `f676f2fb`) proves
`killedWord ≠ 1` differently: the homomorphism `CoreGroup → Equiv.Perm (Fin 4)` built from
`cyclicHom` with `a ↦ swap 0 1 * swap 1 2 = (0 1 2)` and `b ↦ swap 0 1 * swap 1 2 * swap 2 3 =
(0 1 2 3)` (well defined since their cube and fourth power are `1`, by `decide`) sends
`[a, b²]` to a nonidentity permutation (`decide`); a homomorphic image different from `1` forces
`killedWord ≠ 1`.  The statement is the recorded one; only the proof route differs, and the
helpers (`permThree`, `permFour`, `permThree_pow`, `permFour_pow`, `permRepresentation`) are now
`private` (F5).

For the ledger: textbook amendment candidate for P021 (replacing the reduced-word paragraph,
T lines 477–481) — "It is nontrivial because the homomorphism `C₃ ∗ C₄ → S₄`, `a ↦ (0 1 2)`,
`b ↦ (0 1 2 3)`, sends it to a nonidentity permutation."  The N29 `dependencies` would then read
`Equiv.Perm`, `Equiv.swap`, `Monoid.CoprodI.lift` instead of the five `NeWord`/`Word` APIs.

### F7 — the integer-module diamond: bridge recipe for K4

In the recorded binder context `[AddCommGroup E] [Module ℤ E]`, the frozen statements elaborate
the integer structure of submodules and quotients through the additive group:
`Module ℤ ↥(LinearMap.range s.P)` is `AddCommGroup.toIntModule ↥(range s.P)` (not
`Submodule.module (range s.P)`), and `SMul ℤ (E ⧸ L)` in `Primitive L =
NoZeroSMulDivisors ℤ (E ⧸ L)` is `ZSMul.toSMul` (not `Submodule.Quotient.instSMul L`).  The two
structures are equal (`Module ℤ M` is a subsingleton), so every recorded statement is the
textbook statement.  Recipe for consumers (K4 N38–N46) who hold the other structure:

- a basis or `Module.Free/Finite`/`finrank` fact for `Submodule.module`: `convert c using 2;
  exact Subsingleton.elim _ _` (used in this packet, e.g. `rank_two_nilpotent_not_rank_one` with
  `LinearEquiv.finrank_map_eq`);
- `Primitive` against `Submodule.Quotient.instSMul`: rewrite with `zsmul_eq_quotient_smul p :
  (ZSMul.toSMul : SMul ℤ (E ⧸ p)) = Submodule.Quotient.instSMul p` (Integral.lean), e.g.
  `convert h using 2; exact (zsmul_eq_quotient_smul _).symm`;
- bases: `submoduleBasis p b` turns an `AddCommGroup.toIntModule` basis into a `Submodule.module`
  basis (`Basis.map` along `(AddEquiv.refl p).toIntLinearEquiv`); the reverse bridge (a
  `Submodule.module` basis, e.g. from `Submodule.nonempty_basis_of_pid`, as a basis for the
  recorded structure) is the same two-line `Basis.map` with `modM`/`modM₂` exchanged.  It is not
  added here (receipt-only item); K4 may add it next to `submoduleBasis` if it needs it.
- Instance names to expect in `pp.explicit` output: `AddCommGroup.toIntModule`,
  `Submodule.module`, `ZSMul.toSMul`, `SubNegMonoid.toZSMul`, `Submodule.Quotient.instSMul`,
  `Submodule.Quotient.module`.  The same diamond explains why `zsmul_linearMap_apply` (F4) cannot
  be replaced by `LinearMap.smul_apply`.

### F8 — de-facto outputs behind N12/N14

`triangle_identities` (N12) and `triangle_matrices` (N14) are proved by transport from the
standard matrix pair through P007: `evaluation`, `evaluation_generators` (recorded outputs of
N07), `map_triangle`, `matrixPair_triangle_identities`, `matrixPair_triangle_matrices` (helpers,
Triangle.lean) and `matrixPair` (UniversalAlgebra.lean, helper; consumed by Triangle, Inverse,
Conjugacy).  For the ledger: N12/N14 `dependencies` should list `evaluation`,
`evaluation_generators`, `matrixPair`, `map_triangle`; `matrixPair` is a de-facto output (not in
the 172-name N37 manifest) and belongs in the K4 handover as a helper.

### Deletions (branch-only helpers, coordinator ruling)

`ringHomPair`, `toLinRingHom` (F3), `pow_mod_of_pow_eq_one`, `finrank_map_equiv` (F4).  None of
them ever landed in center/native; each is replaced by a Mathlib original or an existing packet
declaration, and their probe lines are removed from `Lib/AxiomAudit.lean` together with those of
the privatised names (F4/F5).  Moved within the packet: `toMatrixRingHom`,
`toMatrixRingHom_apply`, `toMatrixRingHom_injective` (Inverse.lean → Triangle.lean, unchanged).

### Review fixes — final checks (head `670223f4`)

- `lake.sh build Lib` → `Build completed successfully (9586 jobs).`; every touched module
  (`Lib.Algebra.ProjectorExchange.{Integral,Triangle,Inverse,Conjugacy,GroupImage,Obstruction}`)
  built green after its commit; the only packet warning is the intended F2 `hE'` linter warning.
- `lake.sh env lean Lib/AxiomAudit.lean` → exit 0, 0 errors, 0 `sorryAx`; 3687 ×
  `[propext, Classical.choice, Quot.sound]`, 154 × `[propext, Quot.sound]`, 38 × `[propext]`,
  1 × `[Quot.sound]`, 34 × no axioms (20 fewer `#print axioms` lines than before: 21 removed
  probes of deleted/privatised helpers, 1 added for `orientationSign_reversePair`).
- `#print axioms` of the 172 recorded outputs and `orientationSign_reversePair` → 173 names,
  all within `[propext, Classical.choice, Quot.sound]` (11 with no axioms).
- `sigcheck.py all` (ledger §2 signatures against the sources) → `mismatches: 0`.
- closure: `… W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Shared.Proof.LCP` →
  `103200 constants, 0 from modules with prefix Shared.Proof.LCP`; prefix `Hopf` → `103200
  constants, 0`.
- isolation greps (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center, `Center` → Hopf):
  empty; no `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in the packet files;
  `git diff --stat 304a1391 HEAD -- Center Shared Hopf W4W1` empty.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- `git diff --check 304a1391 HEAD` → clean; ledger SHA-256 re-verified
  `16f34c35d58f0f896d0c82b554a4273187fd9c2277403e01646967993dfad931`.
