/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Lib.GroupTheory.FreeProduct.Torsion

/-!
# Classification, naturality, charges and torsion of affine lattice extensions

Extensions `1 → K → E → ℤ/m₀ * ℤ/m₁ → 1` with a fixed action `R` are classified by the classes
of the power vectors `r_i^{m_i} = t_{v_i}` of lifts `r_i` of the generators in
`K^{R_i} / N_i K` (`extensionClassEquiv`, `extension_equiv_iff`); every such extension is
presented by the relations of the deck group. Isomorphisms of affine data induce isomorphisms of
deck groups, equivariant for the realizations, and homeomorphisms of orbit quotients
(`deckMap`, `equivariantOrbitHomeomorph`). An invariant integral character gives a real charge
on the deck group with values `γ(v_i)/m_i` on the lifts (`deckCharge_values`); when
`γ(v_i)` is prime to `m_i`, the affine generators act freely in the expected range and the deck
group is torsion-free (`affine_coprime_free`, `deck_torsion_free`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- An extension of `ℤ/m₀ * ℤ/m₁` by `K` whose conjugation action on `K` is `R`. -/
structure FixedActionExtension [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (R : CyclicFreeProduct m →* Aut K) where
  total : Type u
  [group : Group total]
  extension : GroupExtension (Multiplicative K) total (CyclicFreeProduct m)
  action : ∀ x k, x * extension.inl (Multiplicative.ofAdd k) * x⁻¹ =
    extension.inl (Multiplicative.ofAdd (R (extension.rightHom x) k))

attribute [instance] FixedActionExtension.group

/-- Equivalence of extensions with fixed action. -/
def fixedExtensionSetoid [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (R : CyclicFreeProduct m →* Aut K) :
    Setoid (FixedActionExtension m R) where
  r E E' := Nonempty (E.extension.Equiv E'.extension)
  iseqv := ⟨fun _ => ⟨GroupExtension.Equiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- The subgroup `K^A` of vectors fixed by an automorphism. -/
def fixedSubgroup [Module.Free ℤ K] [Module.Finite ℤ K] (A : Aut K) : AddSubgroup K where
  carrier := {k | A k = k}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := map_zero A
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha]

theorem norm_fixed (A : Aut K) (m : ℕ) (h : A ^ m = 1) (k : K) :
    A (norm A m k) = norm A m k := by
  rw [norm_apply, map_sum]
  have e : ∀ j, A ((A ^ j) k) = (A ^ (j + 1)) k := fun j => by
    rw [pow_succ', LinearEquiv.mul_apply]
  simp only [e]
  have h1 := Finset.sum_range_succ' (fun j => (A ^ j) k) m
  have h2 := Finset.sum_range_succ (fun j => (A ^ j) k) m
  rw [h] at h2
  rw [pow_zero] at h1
  exact add_right_cancel (h1.symm.trans h2)

/-- The norm `N = ∑_{j<m} A^j` as a map into the fixed vectors. -/
def normToFixed [Module.Free ℤ K] [Module.Finite ℤ K] (A : Aut K) (m : ℕ) (h : A ^ m = 1) : K →+ fixedSubgroup A :=
  (norm A m).codRestrict (fixedSubgroup A) (fun k => norm_fixed A m h k)

theorem fixedExtension_ker [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (y : E.total)
    (hy : E.extension.rightHom y = 1) : ∃ k : K, y = E.extension.inl (Multiplicative.ofAdd k) := by
  have : y ∈ E.extension.rightHom.ker := hy
  rw [← E.extension.range_inl_eq_ker_rightHom] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨Multiplicative.toAdd k, hk.symm⟩

theorem fixedExtension_conj [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (r : E.total) (i : Fin 2)
    (hr : E.extension.rightHom r = cyclicGenerator m i) (k : K) :
    r * E.extension.inl (Multiplicative.ofAdd k) * r⁻¹ =
      E.extension.inl (Multiplicative.ofAdd (R (cyclicGenerator m i) k)) := by
  rw [E.action, hr]

/-- Two lifts of a generator differ by a translation, and their power vectors by a norm. -/
theorem fixedExtension_lift_change [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (i : Fin 2)
    (r r' : E.total) (hr : E.extension.rightHom r = cyclicGenerator m i)
    (hr' : E.extension.rightHom r' = cyclicGenerator m i) (v v' : K)
    (hv : r ^ m i = E.extension.inl (Multiplicative.ofAdd v))
    (hv' : r' ^ m i = E.extension.inl (Multiplicative.ofAdd v')) :
    ∃ k, v' = v + norm (R (cyclicGenerator m i)) (m i) k := by
  obtain ⟨k, hk⟩ := fixedExtension_ker E (r' * r⁻¹) (by rw [map_mul, map_inv, hr, hr', mul_inv_cancel])
  have hr'' : r' = E.extension.inl (Multiplicative.ofAdd k) * r := by rw [← hk, inv_mul_cancel_right]
  have := norm_change E.extension.inl r (R (cyclicGenerator m i)) (fixedExtension_conj E r i hr) k (m i)
  rw [← hr'', hv', hv, ← map_mul, ← ofAdd_add] at this
  exact ⟨k, by rw [add_comm]; exact Multiplicative.ofAdd.injective (E.extension.inl_injective this)⟩

theorem extension_power_invariant [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (R : CyclicFreeProduct m →* Aut K)
    (E : FixedActionExtension m R) (r : Fin 2 → E.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i) (v : Fin 2 → K)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) :
    ∀ i, R (cyclicGenerator m i) (v i) = v i := by
  intro i
  have h1 := fixedExtension_conj E (r i) i (hr i) (v i)
  have h2 : r i * E.extension.inl (Multiplicative.ofAdd (v i)) * (r i)⁻¹ =
      E.extension.inl (Multiplicative.ofAdd (v i)) := by
    rw [← hv, ← pow_succ', pow_succ, mul_inv_cancel_right]
  exact Multiplicative.ofAdd.injective (E.extension.inl_injective (h1.symm.trans h2))

/-- The affine data `(m, R(a_i), v)` of an extension with power vectors `v`. -/
@[reducible] def extensionData [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i)
    (R : CyclicFreeProduct m →* Aut K) (v : Fin 2 → K)
    (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i) : FiniteAffineData K where
  order := m
  order_ge_two := hm
  linear i := R (cyclicGenerator m i)
  power i := by rw [← map_pow, cyclicGenerator_pow, map_one]
  vector := v
  fixed := hfix

/-- The homomorphism from the presented deck group onto an extension, along lifts `r_i`. -/
def extensionLift [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ} (hm : ∀ i, 2 ≤ m i)
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (r : Fin 2 → E.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i) (v : Fin 2 → K)
    (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) :
    PresentedGroup (deckRelators (extensionData m hm R v hfix)) →* E.total :=
  PresentedGroup.toGroup (f := Sum.elim (fun k => E.extension.inl (Multiplicative.ofAdd k)) r) (by
    rintro r0 (⟨k, l, rfl⟩ | ⟨i, k, rfl⟩ | ⟨i, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl]
      rw [← map_mul, ← ofAdd_add, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      exact mul_inv_eq_one.2 (fixedExtension_conj E (r i) i (hr i) k)
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      exact mul_inv_eq_one.2 (hv i))

theorem extensionLift_inl [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    (hm : ∀ i, 2 ≤ m i) {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R)
    (r : Fin 2 → E.total) (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i)
    (v : Fin 2 → K) (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) (k : K) :
    extensionLift hm E r hr v hfix hv (PresentedGroup.of (.inl k)) =
      E.extension.inl (Multiplicative.ofAdd k) :=
  PresentedGroup.toGroup.of _

theorem extensionLift_inr [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    (hm : ∀ i, 2 ≤ m i) {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R)
    (r : Fin 2 → E.total) (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i)
    (v : Fin 2 → K) (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) (i : Fin 2) :
    extensionLift hm E r hr v hfix hv (PresentedGroup.of (.inr i)) = r i :=
  PresentedGroup.toGroup.of _

theorem cyclicFreeProduct_closure (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i) :
    Subgroup.closure (Set.range (cyclicGenerator m)) = ⊤ :=
  eq_top_iff.2 fun g _ => cyclicFreeProduct_induction hm (one_mem _)
    (fun i => Subgroup.subset_closure (Set.mem_range_self i)) (fun _ _ hx hy => mul_mem hx hy) g

theorem extensionLift_bijective [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    (hm : ∀ i, 2 ≤ m i) {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R)
    (r : Fin 2 → E.total) (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i)
    (v : Fin 2 → K) (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) :
    Function.Bijective (extensionLift hm E r hr v hfix hv) := by
  have hφt : ∀ k, extensionLift hm E r hr v hfix hv
      (presentedTranslation (extensionData m hm R v hfix) k) = E.extension.inl k := fun k =>
    extensionLift_inl hm E r hr v hfix hv (Multiplicative.toAdd k)
  have hφr := extensionLift_inr hm E r hr v hfix hv
  constructor
  · have hcomp : (presentedBase (extensionData m hm R v hfix)).comp
        (E.extension.rightHom.comp (extensionLift hm E r hr v hfix hv)) =
          QuotientGroup.mk' _ := by
      apply PresentedGroup.ext
      rintro (k | i)
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, extensionLift_inl,
          ← E.extension.rightHom.comp_apply, E.extension.rightHom_comp_inl, MonoidHom.one_apply,
          map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨Multiplicative.ofAdd k, rfl⟩
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφr, hr]
        rw [presentedBase, cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]
        rfl
    rw [injective_iff_map_eq_one]
    intro g hg
    have h1 : QuotientGroup.mk' (presentedTranslation (extensionData m hm R v hfix)).range g = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, hg, map_one, map_one]
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    obtain ⟨k, rfl⟩ := h1
    rw [hφt] at hg
    have hk : k = 1 := E.extension.inl_injective (hg.trans (map_one _).symm)
    rw [hk, map_one]
  · intro x
    have hS : (extensionLift hm E r hr v hfix hv).range.map E.extension.rightHom = ⊤ := by
      rw [eq_top_iff, ← cyclicFreeProduct_closure m hm, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨r i, ⟨PresentedGroup.of (.inr i), hφr i⟩, hr i⟩
    obtain ⟨y, hyS, hy⟩ := Subgroup.mem_map.1 (hS ▸ Subgroup.mem_top (E.extension.rightHom x))
    obtain ⟨k, hk⟩ := fixedExtension_ker E (x * y⁻¹) (by rw [map_mul, map_inv, hy, mul_inv_cancel])
    have hx : x = E.extension.inl (Multiplicative.ofAdd k) * y := by rw [← hk, inv_mul_cancel_right]
    rw [hx]
    exact mul_mem (MonoidHom.mem_range.2 ⟨PresentedGroup.of (.inl k), extensionLift_inl hm E r hr v hfix hv k⟩) hyS

/-- Two extensions with lifts having the same power vectors are equivalent. -/
theorem extension_equiv_of_vectors [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    (hm : ∀ i, 2 ≤ m i) {R : CyclicFreeProduct m →* Aut K} (E E' : FixedActionExtension m R)
    (r : Fin 2 → E.total) (r' : Fin 2 → E'.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i)
    (hr' : ∀ i, E'.extension.rightHom (r' i) = cyclicGenerator m i) (v : Fin 2 → K)
    (hfix : ∀ i, R (cyclicGenerator m i) (v i) = v i)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i)))
    (hv' : ∀ i, r' i ^ m i = E'.extension.inl (Multiplicative.ofAdd (v i))) :
    Nonempty (E.extension.Equiv E'.extension) := by
  let φ := MulEquiv.ofBijective _ (extensionLift_bijective hm E r hr v hfix hv)
  let φ' := MulEquiv.ofBijective _ (extensionLift_bijective hm E' r' hr' v hfix hv')
  have hπ : E'.extension.rightHom.comp (extensionLift hm E' r' hr' v hfix hv') =
      E.extension.rightHom.comp (extensionLift hm E r hr v hfix hv) := by
    apply PresentedGroup.ext
    rintro (k | i)
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, extensionLift_inl, extensionLift_inl,
        ← E'.extension.rightHom.comp_apply, E'.extension.rightHom_comp_inl, ← E.extension.rightHom.comp_apply, E.extension.rightHom_comp_inl]
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, extensionLift_inr, extensionLift_inr, hr,
        hr']
  refine ⟨{ toMulEquiv := φ.symm.trans φ', inl_comm := ?_, rightHom_comm := ?_ }⟩
  · funext k
    have hk : φ.symm (E.extension.inl k) = PresentedGroup.of (.inl (Multiplicative.toAdd k)) := by
      rw [MulEquiv.symm_apply_eq]
      exact (extensionLift_inl hm E r hr v hfix hv (Multiplicative.toAdd k)).symm
    simp only [Function.comp_apply, MulEquiv.trans_apply, hk]
    exact extensionLift_inl hm E' r' hr' v hfix hv' _
  · funext x
    simp only [Function.comp_apply, MulEquiv.trans_apply]
    have := congrArg (fun f => f (φ.symm x)) hπ
    simp only [MonoidHom.comp_apply] at this
    change E'.extension.rightHom (φ' (φ.symm x)) = _
    rw [MulEquiv.ofBijective_apply, this]
    exact congrArg E.extension.rightHom (φ.apply_symm_apply x)

theorem extension_equiv_iff [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i)
    (R : CyclicFreeProduct m →* Aut K)
    (E E' : FixedActionExtension m R) (r : Fin 2 → E.total) (r' : Fin 2 → E'.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i)
    (hr' : ∀ i, E'.extension.rightHom (r' i) = cyclicGenerator m i)
    (v v' : Fin 2 → K)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i)))
    (hv' : ∀ i, r' i ^ m i = E'.extension.inl (Multiplicative.ofAdd (v' i))) :
    Nonempty (E.extension.Equiv E'.extension) ↔
      ∀ i, ∃ k : K, v i - v' i = norm (R (cyclicGenerator m i)) (m i) k := by
  constructor
  · rintro ⟨e⟩ i
    obtain ⟨k, hk⟩ := fixedExtension_lift_change E' i (r' i) (e (r i)) (hr' i)
      (by rw [e.rightHom_map, hr]) (v' i) (v i) (hv' i) (by rw [← map_pow, hv, e.map_inl])
    exact ⟨k, by rw [hk]; abel⟩
  · intro h
    choose k hk using h
    have hfix := extension_power_invariant m R E r hr v hv
    refine extension_equiv_of_vectors hm E E' r
      (fun i => E'.extension.inl (Multiplicative.ofAdd (k i)) * r' i) hr ?_ v hfix hv ?_
    · intro i
      rw [map_mul, hr', ← E'.extension.rightHom.comp_apply, E'.extension.rightHom_comp_inl,
        MonoidHom.one_apply, one_mul]
    · intro i
      rw [norm_change E'.extension.inl (r' i) (R (cyclicGenerator m i))
        (fixedExtension_conj E' (r' i) i (hr' i)) (k i) (m i), hv' i, ← map_mul, ← ofAdd_add,
        ← hk i]
      congr 2
      abel

theorem normalized_shift_counterexample :
    ((1,0) : ℝ × ℝ) ≠ ((1/2,1/2) : ℝ × ℝ) ∧
    ¬ ∃ z : ℤ × ℤ, ((1,0) : ℝ × ℝ) - (1/2,1/2) = ((z.1 : ℝ),(z.2 : ℝ)) := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    norm_num at this
  · rintro ⟨z, hz⟩
    have h1 := congrArg Prod.fst hz
    simp only [Prod.fst_sub] at h1
    have h2 : (2 * z.1 : ℤ) = 1 := by
      have : ((2 * z.1 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

theorem normToFixed_value [Module.Free ℤ K] [Module.Finite ℤ K] (A : Aut K) (m : ℕ) (h : A ^ m = 1) (k : K) :
    (normToFixed A m h k : K) = norm A m k := rfl

/-- A chosen lift of a generator in an extension. -/
def chosenLift [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (i : Fin 2) : E.total :=
  (E.extension.rightHom_surjective (cyclicGenerator m i)).choose

theorem chosenLift_spec [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (i : Fin 2) :
    E.extension.rightHom (chosenLift E i) = cyclicGenerator m i :=
  (E.extension.rightHom_surjective (cyclicGenerator m i)).choose_spec

/-- The power vector of the chosen lift. -/
def chosenVector [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (i : Fin 2) : K :=
  (fixedExtension_ker E (chosenLift E i ^ m i)
    (by rw [map_pow, chosenLift_spec, cyclicGenerator_pow])).choose

theorem chosenVector_spec [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (E : FixedActionExtension m R) (i : Fin 2) :
    chosenLift E i ^ m i = E.extension.inl (Multiplicative.ofAdd (chosenVector E i)) :=
  (fixedExtension_ker E (chosenLift E i ^ m i)
    (by rw [map_pow, chosenLift_spec, cyclicGenerator_pow])).choose_spec

/-- The class of an extension: the power vectors modulo norms. -/
def extensionClass [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (hpow : ∀ i, R (cyclicGenerator m i) ^ m i = 1)
    (E : FixedActionExtension m R) :
    ∀ i, fixedSubgroup (R (cyclicGenerator m i)) ⧸
      (normToFixed (R (cyclicGenerator m i)) (m i) (hpow i)).range := fun i =>
  QuotientAddGroup.mk ⟨chosenVector E i, extension_power_invariant m R E (chosenLift E)
    (chosenLift_spec E) (chosenVector E) (chosenVector_spec E) i⟩

theorem extensionClass_eq [Module.Free ℤ K] [Module.Finite ℤ K] {m : Fin 2 → ℕ}
    {R : CyclicFreeProduct m →* Aut K} (hpow : ∀ i, R (cyclicGenerator m i) ^ m i = 1)
    (E : FixedActionExtension m R) (r : Fin 2 → E.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i) (v : Fin 2 → K)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) (i : Fin 2) :
    extensionClass hpow E i = QuotientAddGroup.mk ⟨v i, extension_power_invariant m R E r hr v hv i⟩ := by
  obtain ⟨k, hk⟩ := fixedExtension_lift_change E i (chosenLift E i) (r i) (chosenLift_spec E i)
    (hr i) _ (v i) (chosenVector_spec E i) (hv i)
  rw [extensionClass, QuotientAddGroup.eq]
  refine ⟨k, Subtype.ext ?_⟩
  rw [normToFixed_value, AddSubgroup.coe_add, AddSubgroup.coe_neg]
  change _ = -chosenVector E i + v i
  rw [hk]
  abel

/-- The extension given by the deck group of the affine data with power vectors `w`. -/
def deckFixedExtension [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i)
    (R : CyclicFreeProduct m →* Aut K) (w : Fin 2 → K)
    (hw : ∀ i, R (cyclicGenerator m i) (w i) = w i) : FixedActionExtension m R where
  total := Deck (extensionData m hm R w hw)
  extension := deckExtension (extensionData m hm R w hw)
  action x k := by
    have hlat : latticeAction (extensionData m hm R w hw) = R := by
      apply Monoid.CoprodI.ext_hom
      intro i
      have : NeZero (m i) := ⟨by have := hm i; omega⟩
      apply cyclic_hom_ext
      exact latticeAction_generator (extensionData m hm R w hw) i
    refine (deck_conjugation _ x k).trans ?_
    rw [hlat]
    rfl

/-- Extensions with fixed action are classified by their power vectors modulo norms. -/
def extensionClassEquiv [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i)
    (R : CyclicFreeProduct m →* Aut K)
    (hpow : ∀ i, R (cyclicGenerator m i) ^ m i = 1) :
    Quotient (fixedExtensionSetoid m R) ≃
      (∀ i, fixedSubgroup (R (cyclicGenerator m i)) ⧸
        (normToFixed (R (cyclicGenerator m i)) (m i) (hpow i)).range) where
  toFun := Quotient.lift (extensionClass hpow) (by
    rintro E E' ⟨e⟩
    funext i
    exact (extensionClass_eq hpow E' (fun i => e (chosenLift E i))
      (fun i => by rw [e.rightHom_map, chosenLift_spec]) (chosenVector E)
      (fun i => by rw [← map_pow, chosenVector_spec, e.map_inl]) i).symm)
  invFun c := Quotient.mk _ (deckFixedExtension m hm R (fun i => ((c i).out : K))
    (fun i => (c i).out.2))
  left_inv := by
    rintro ⟨E⟩
    apply Quotient.sound
    change Nonempty (GroupExtension.Equiv _ _)
    rw [extension_equiv_iff m hm R _ E (finiteLift _) (chosenLift E) (fun i => rfl)
      (chosenLift_spec E) _ (chosenVector E) (fun i => deck_power _ i) (chosenVector_spec E)]
    intro i
    have h := QuotientAddGroup.out_eq' (extensionClass hpow E i)
    rw [extensionClass, QuotientAddGroup.eq] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    have := congrArg Subtype.val hk
    rw [normToFixed_value, AddSubgroup.coe_add, AddSubgroup.coe_neg] at this
    rw [map_neg, this]
    change ((extensionClass hpow E i).out : K) - chosenVector E i =
      -(-((extensionClass hpow E i).out : K) + chosenVector E i)
    abel
  right_inv c := by
    funext i
    change extensionClass hpow (deckFixedExtension m hm R _ _) i = c i
    rw [extensionClass_eq hpow _ (finiteLift _) (fun i => rfl) _ (fun i => deck_power _ i)]
    exact QuotientAddGroup.out_eq' (c i)

theorem extensionClassEquiv_power [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ i, 2 ≤ m i)
    (R : CyclicFreeProduct m →* Aut K)
    (hpow : ∀ i, R (cyclicGenerator m i) ^ m i = 1)
    (E : FixedActionExtension m R) (r : Fin 2 → E.total)
    (hr : ∀ i, E.extension.rightHom (r i) = cyclicGenerator m i) (v : Fin 2 → K)
    (hv : ∀ i, r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) (i : Fin 2) :
    extensionClassEquiv m hm R hpow (Quotient.mk _ E) i =
      QuotientAddGroup.mk ⟨v i, extension_power_invariant m R E r hr v hv i⟩ :=
  extensionClass_eq hpow E r hr v hv i

theorem fixedSubgroup_mem [Module.Free ℤ K] [Module.Finite ℤ K] (A : Aut K) (k : K) : k ∈ fixedSubgroup A ↔ A k = k :=
  Iff.rfl

theorem fixedExtensionSetoid_rel [Module.Free ℤ K] [Module.Finite ℤ K] (m : Fin 2 → ℕ) (A : CyclicFreeProduct m →* Aut K)
    (E E' : FixedActionExtension m A) :
    (fixedExtensionSetoid m A).r E E' ↔ Nonempty (E.extension.Equiv E'.extension) :=
  Iff.rfl

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- An isomorphism of finite affine data: a lattice isomorphism intertwining the automorphisms
and the vectors, with equal orders. -/
structure AffineDataIso [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (D : FiniteAffineData K) (D' : FiniteAffineData L) where
  lattice : K ≃+ L
  order_eq : D.order = D'.order
  linear_comm : ∀ i k, lattice (D.linear i k) = D'.linear i (lattice k)
  vector_comm : ∀ i, lattice (D.vector i) = D'.vector i

/-- The free products for equal orders are identified. -/
def cyclicCongr {m m' : Fin 2 → ℕ} (h : m = m') : CyclicFreeProduct m ≃* CyclicFreeProduct m' :=
  h ▸ MulEquiv.refl _

theorem cyclicCongr_generator {m m' : Fin 2 → ℕ} (h : m = m') (i : Fin 2) :
    cyclicCongr h (cyclicGenerator m i) = cyclicGenerator m' i := by
  subst h; rfl

theorem cyclicCongr_heq {m m' : Fin 2 → ℕ} (h : m = m') (g : CyclicFreeProduct m) :
    HEq (cyclicCongr h g) g := by
  subst h; rfl

theorem cyclicCongr_symm_apply {m m' : Fin 2 → ℕ} (h : m = m') (g : CyclicFreeProduct m) :
    cyclicCongr h.symm (cyclicCongr h g) = g := by
  subst h; rfl

theorem cyclicCongr_trans_apply {m m' m'' : Fin 2 → ℕ} (h : m = m') (h' : m' = m'')
    (g : CyclicFreeProduct m) :
    cyclicCongr (h.trans h') g = cyclicCongr h' (cyclicCongr h g) := by
  subst h; subst h'; rfl

/-- The inverse isomorphism of affine data. -/
def AffineDataIso.symm [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D') :
    AffineDataIso D' D where
  lattice := f.lattice.symm
  order_eq := f.order_eq.symm
  linear_comm i k := by
    apply f.lattice.injective
    rw [f.linear_comm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  vector_comm i := by rw [AddEquiv.symm_apply_eq, f.vector_comm]

theorem realEquiv_trans_apply {K' : Type u} [AddCommGroup K'] (e : K ≃+ L) (e' : L ≃+ K')
    (x : RealSpace K) : realEquiv (e.trans e') x = realEquiv e' (realEquiv e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem realEquiv_refl_apply (x : RealSpace K) : realEquiv (AddEquiv.refl K) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

theorem realEquiv_symm_apply_apply (e : K ≃+ L) (x : RealSpace K) :
    realEquiv e.symm (realEquiv e x) = x := by
  rw [← realEquiv_trans_apply, AddEquiv.self_trans_symm, realEquiv_refl_apply]

theorem AffineDataIso.latticeAction_comm [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (g : CyclicFreeProduct D.order) (k : K) :
    f.lattice (latticeAction D g k) = latticeAction D' (cyclicCongr f.order_eq g) (f.lattice k) := by
  induction g using cyclicFreeProduct_induction D.order_ge_two generalizing k with
  | h1 => simp
  | hgen i => rw [latticeAction_generator, cyclicCongr_generator, latticeAction_generator, f.linear_comm]
  | hmul a b ha hb => rw [map_mul, map_mul, map_mul, LinearEquiv.mul_apply, ha, hb, LinearEquiv.mul_apply]

theorem AffineDataIso.realAction_comm [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (g : CyclicFreeProduct D.order) (x : RealSpace K) :
    realEquiv f.lattice (realAction D g x) =
      realAction D' (cyclicCongr f.order_eq g) (realEquiv f.lattice x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    simp only [realAction, realEquiv_apply_tmul, LinearEquiv.coe_toAddEquiv]
    exact congrArg (r ⊗ₜ[ℤ] ·) (f.latticeAction_comm g k)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem AffineDataIso.affineShift_comm [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (i : Fin 2) :
    realEquiv f.lattice (affineShift D i) = affineShift D' i := by
  rw [affineShift, map_smul, realEquiv_latticeInclusion, f.vector_comm, congrFun f.order_eq i]
  rfl

/-- The homomorphism of tori induced by a lattice isomorphism. -/
def torusEquivMap (e : K ≃+ L) : LatticeTorus K →+ LatticeTorus L :=
  QuotientAddGroup.map _ _ (realEquiv e).toLinearMap.toAddMonoidHom (by
    rintro _ ⟨k, rfl⟩
    exact ⟨e k, (realEquiv_latticeInclusion e k).symm⟩)

theorem torusEquivMap_mk (e : K ≃+ L) (x : RealSpace K) :
    torusEquivMap e (torusMk x) = torusMk (realEquiv e x) := rfl

theorem affineCocycle_generator [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (i : Fin 2) : affineCocycle D (cyclicGenerator D.order i) = torusMk (affineShift D i) := by
  rw [affineCocycle, affineTorusAction_generator, affineGenerator_apply, map_zero, zero_add]

theorem AffineDataIso.affineCocycle_comm [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (g : CyclicFreeProduct D.order) :
    torusEquivMap f.lattice (affineCocycle D g) = affineCocycle D' (cyclicCongr f.order_eq g) := by
  induction g using cyclicFreeProduct_induction D.order_ge_two with
  | h1 => rw [map_one, affineCocycle_one, affineCocycle_one, map_zero]
  | hgen i =>
    rw [cyclicCongr_generator, affineCocycle_generator, affineCocycle_generator, torusEquivMap_mk,
      f.affineShift_comm]
  | hmul a b ha hb =>
    obtain ⟨x, hx⟩ := torusMk_surjective (affineCocycle D b)
    rw [map_mul, affineCocycle_mul, affineCocycle_mul, map_add, ha, ← hb, ← hx,
      torusLinearAction_mk, torusEquivMap_mk, torusEquivMap_mk, f.realAction_comm, torusLinearAction_mk]

/-- The map of deck groups underlying an isomorphism of affine data. -/
def deckMapFun [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D') (x : Deck D) :
    Deck D' :=
  ⟨cyclicCongr f.order_eq x.base, realEquiv f.lattice x.shift, by
    rw [← torusEquivMap_mk, x.compatible, f.affineCocycle_comm]⟩

/-- The isomorphism of deck groups induced by an isomorphism of affine data. -/
def deckMap [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') : Deck D ≃* Deck D' where
  toFun := deckMapFun f
  invFun := deckMapFun f.symm
  left_inv x := deck_ext (cyclicCongr_symm_apply _ _) (realEquiv_symm_apply_apply _ _)
  right_inv y := deck_ext (cyclicCongr_symm_apply _ _) (by
    change realEquiv f.lattice (realEquiv f.lattice.symm y.shift) = y.shift
    have := realEquiv_symm_apply_apply f.lattice.symm y.shift
    rwa [AddEquiv.symm_symm] at this)
  map_mul' x y := by
    apply deck_ext
    · exact map_mul (cyclicCongr f.order_eq) x.base y.base
    · change realEquiv f.lattice (x.shift + realAction D x.base y.shift) =
        realEquiv f.lattice x.shift +
          realAction D' (cyclicCongr f.order_eq x.base) (realEquiv f.lattice y.shift)
      rw [map_add, f.realAction_comm]

theorem deckMap_coordinates [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (x : Deck D) :
    (deckMap f x).shift = realEquiv f.lattice x.shift ∧
    (∀ k, deckMap f (translation D (Multiplicative.ofAdd k)) =
      translation D' (Multiplicative.ofAdd (f.lattice k))) ∧
    (∀ i, deckMap f (finiteLift D i) = finiteLift D' i) :=
  ⟨rfl, fun k => deck_ext (map_one (cyclicCongr f.order_eq)) (realEquiv_latticeInclusion _ k),
    fun i => deck_ext (cyclicCongr_generator _ i) (f.affineShift_comm i)⟩

/-- The module topology of `ℝ ⊗ K`. -/
instance realSpace_isModuleTopology : IsModuleTopology ℝ (RealSpace K) := ⟨rfl⟩

/-- Addition on `ℝ ⊗ K` is continuous. -/
instance realSpace_continuousAdd : ContinuousAdd (RealSpace K) :=
  IsModuleTopology.toContinuousAdd ℝ (RealSpace K)

/-- The homeomorphism `ℝ ⊗ K ≃ ℝ ⊗ L` of a lattice isomorphism. -/
def realHomeomorph [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K ≃+ L)  
      : RealSpace K ≃ₜ RealSpace L where
  toEquiv := (realEquiv f).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (realEquiv f).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap (realEquiv f).symm.toLinearMap

/-- The orbit relation of a group action. -/
def orbitRelation {J X : Type u} [Group J] (rho : J →* Equiv.Perm X) : Setoid X where
  r x y := ∃ g, rho g x = y
  iseqv := ⟨fun x => ⟨1, by rw [map_one]; rfl⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, map_inv]; exact (rho g).symm_apply_apply _⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩⟩

/-- An equivariant homeomorphism induces a homeomorphism of orbit quotients. -/
def equivariantOrbitHomeomorph {J J' X X' : Type u} [Group J] [Group J']
    [TopologicalSpace X] [TopologicalSpace X'] (rho : J →* Equiv.Perm X)
    (rho' : J' →* Equiv.Perm X') (f : J ≃* J') (h : X ≃ₜ X')
    (comm : ∀ g x, h (rho g x) = rho' (f g) (h x)) :
    Quotient (orbitRelation rho) ≃ₜ Quotient (orbitRelation rho') where
  toFun := Quotient.map' h (fun _ _ ⟨g, hg⟩ => ⟨f g, by rw [← comm, hg]⟩)
  invFun := Quotient.map' h.symm (fun x y ⟨g, hg⟩ => ⟨f.symm g, h.injective (by
    rw [comm, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      hg])⟩)
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (h.symm_apply_apply x)
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (h.apply_symm_apply x)
  continuous_toFun := Continuous.quotient_map' h.continuous _
  continuous_invFun := Continuous.quotient_map' h.symm.continuous _

theorem equivariantOrbitHomeomorph_mk {J J' X X' : Type u} [Group J] [Group J']
    [TopologicalSpace X] [TopologicalSpace X'] (rho : J →* Equiv.Perm X)
    (rho' : J' →* Equiv.Perm X') (f : J ≃* J') (h : X ≃ₜ X')
    (comm : ∀ g x, h (rho g x) = rho' (f g) (h x)) (x : X) :
    equivariantOrbitHomeomorph rho rho' f h comm (Quotient.mk _ x) = Quotient.mk _ (h x) := rfl

/-- The identity isomorphism of affine data. -/
def AffineDataIso.refl [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : AffineDataIso D D where
  lattice := AddEquiv.refl K
  order_eq := rfl
  linear_comm _ _ := rfl
  vector_comm _ := rfl

/-- The composite of isomorphisms of affine data. -/
def AffineDataIso.trans [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {K' : Type u} [AddCommGroup K'] [Module.Free ℤ K'] [Module.Finite ℤ K']
    {D : FiniteAffineData K} {D' : FiniteAffineData L} {D'' : FiniteAffineData K'}
    (f : AffineDataIso D D') (g : AffineDataIso D' D'') : AffineDataIso D D'' where
  lattice := f.lattice.trans g.lattice
  order_eq := f.order_eq.trans g.order_eq
  linear_comm i k := by rw [AddEquiv.trans_apply, AddEquiv.trans_apply, f.linear_comm, g.linear_comm]
  vector_comm i := by rw [AddEquiv.trans_apply, f.vector_comm, g.vector_comm]

theorem deckMap_coherence [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {K' : Type u} [AddCommGroup K'] [Module.Free ℤ K'] [Module.Finite ℤ K']
    {D : FiniteAffineData K} {D' : FiniteAffineData L} {D'' : FiniteAffineData K'}
    (f : AffineDataIso D D') (g : AffineDataIso D' D'') :
    deckMap (f.trans g) = (deckMap f).trans (deckMap g) ∧
    deckMap (AffineDataIso.refl D) = MulEquiv.refl (Deck D) :=
  ⟨MulEquiv.ext fun _ => deck_ext (cyclicCongr_trans_apply _ _ _) (realEquiv_trans_apply _ _ _),
    MulEquiv.ext fun _ => deck_ext rfl (realEquiv_refl_apply _)⟩

theorem realHomeomorph_apply [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K ≃+ L)  
      (x : RealSpace K) :
    realHomeomorph f x = realEquiv f x := rfl

theorem deckMap_product_equivariant [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') {H : Type u} (rho : CyclicFreeProduct D.order →* Equiv.Perm H)
    (rho' : CyclicFreeProduct D'.order →* Equiv.Perm H)
    (hrho : ∀ x : Deck D, rho' (deckMap f x).base = rho x.base) (x : Deck D) (p : H × RealSpace K) :
    Prod.map id (realEquiv f.lattice) (deckRealization D rho x p) =
      deckRealization D' rho' (deckMap f x) (Prod.map id (realEquiv f.lattice) p) := by
  rw [deckRealization_apply, deckRealization_apply, Prod.map_apply, Prod.map_apply, hrho]
  refine Prod.ext rfl ?_
  change realEquiv f.lattice (realAction D x.base p.2 + x.shift) =
    realAction D' (cyclicCongr f.order_eq x.base) (realEquiv f.lattice p.2) +
      realEquiv f.lattice x.shift
  rw [map_add, f.realAction_comm]

theorem orbitRelation_rel {J X : Type u} [Group J] (rho : J →* Equiv.Perm X) (x y : X) :
    (orbitRelation rho).r x y ↔ ∃ g, rho g x = y := Iff.rfl

theorem deckMap_base [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (x : Deck D) : HEq (deckMap f x).base x.base :=
  cyclicCongr_heq _ _

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The real-linear extension `ℝ ⊗ K → ℝ` of an integral character. -/
def realCharacter [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) : RealSpace K →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℝ →ₗ[ℝ] ℝ) gamma.toIntLinearMap

theorem realCharacter_tmul [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) (r : ℝ) (k : K) :
    realCharacter gamma (r ⊗ₜ[ℤ] k) = r * gamma k := by
  simp [realCharacter, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul, mul_comm]

theorem realCharacter_realEquiv [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ)
    (A : Aut K) (hA : ∀ k, gamma (A k) = gamma k) (x : RealSpace K) :
    realCharacter gamma (realEquiv A.toAddEquiv x) = realCharacter gamma x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realCharacter_tmul, realCharacter_tmul]
    exact congrArg (fun z : ℤ => r * (z : ℝ)) (hA k)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem gamma_pow_invariant {gamma : K →+ ℤ} {A : Aut K} (hA : ∀ k, gamma (A k) = gamma k)
    (j : ℕ) (k : K) : gamma ((A ^ j) k) = gamma k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', LinearEquiv.mul_apply, hA, ih]

theorem gamma_latticeAction [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hinv : ∀ i k, gamma (D.linear i k) = gamma k)
    (g : CyclicFreeProduct D.order) (k : K) : gamma (latticeAction D g k) = gamma k := by
  induction g using cyclicFreeProduct_induction D.order_ge_two generalizing k with
  | h1 => rw [map_one]; rfl
  | hgen i => rw [latticeAction_generator, hinv]
  | hmul a b ha hb => rw [map_mul, LinearEquiv.mul_apply, ha, hb]

/-- The real charge `(g, c) ↦ γ(c)` of the deck group of an invariant character. -/
def deckCharge [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    Deck D →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (realCharacter gamma x.shift)
  map_one' := by
    change Multiplicative.ofAdd (realCharacter gamma 0) = 1
    rw [map_zero]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (realCharacter gamma (x.shift + realAction D x.base y.shift)) =
      Multiplicative.ofAdd (realCharacter gamma x.shift) *
        Multiplicative.ofAdd (realCharacter gamma y.shift)
    rw [map_add, realAction, realCharacter_realEquiv gamma _ (gamma_latticeAction D gamma hinv x.base),
      ofAdd_add]

theorem deckCharge_apply [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (x : Deck D) :
    (deckCharge D gamma hinv x).toAdd = realCharacter gamma x.shift := rfl

theorem peripheral_shift [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    ((finiteLift D 0 * finiteLift D 1)⁻¹).shift =
      -realAction D ((cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹)
        (affineShift D 0 + realEquiv (D.linear 0) (affineShift D 1)) := by
  change -realAction D ((cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹)
    (affineShift D 0 + realAction D (cyclicGenerator D.order 0) (affineShift D 1)) = _
  rw [realAction_generator]
  rfl

theorem deckCharge_values [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    (∀ k, (deckCharge D gamma hinv (translation D (Multiplicative.ofAdd k))).toAdd = gamma k) ∧
    (∀ i, (deckCharge D gamma hinv (finiteLift D i)).toAdd =
      (gamma (D.vector i) : ℝ) / D.order i) ∧
    (deckCharge D gamma hinv ((finiteLift D 0 * finiteLift D 1)⁻¹)).toAdd =
      -(gamma (D.vector 0) : ℝ) / D.order 0 - (gamma (D.vector 1) : ℝ) / D.order 1 ∧
    (∀ i k, gamma (norm (D.linear i) (D.order i) k) = (D.order i : ℤ) * gamma k) := by
  have h1 : ∀ k, (deckCharge D gamma hinv (translation D (Multiplicative.ofAdd k))).toAdd =
      gamma k := fun k => by
    rw [deckCharge_apply, (translation_coordinates D k).2, latticeInclusion_apply,
      realCharacter_tmul, one_mul]
  have h2 : ∀ i, (deckCharge D gamma hinv (finiteLift D i)).toAdd =
      (gamma (D.vector i) : ℝ) / D.order i := fun i => by
    rw [deckCharge_apply, (finiteLift_coordinates D i).2, affineShift, map_smul,
      latticeInclusion_apply, realCharacter_tmul, one_mul, smul_eq_mul, div_eq_inv_mul]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [map_inv, map_mul, toAdd_inv, toAdd_mul, h2, h2]
    ring
  · intro i k
    rw [norm_apply, map_sum]
    simp only [gamma_pow_invariant (hinv i), Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem deckCharge_integral [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (x : Deck D) :
    ∃ z : ℤ, (Nat.lcm (D.order 0) (D.order 1) : ℝ) * (deckCharge D gamma hinv x).toAdd = z := by
  let T : Subgroup (Multiplicative ℝ) :=
    { carrier := {y | ∃ z : ℤ, (Nat.lcm (D.order 0) (D.order 1) : ℝ) * y.toAdd = z}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {a b} ⟨za, ha⟩ ⟨zb, hb⟩ => ⟨za + zb, by
        rw [toAdd_mul, mul_add, ha, hb]; push_cast; ring⟩
      inv_mem' := fun {a} ⟨za, ha⟩ => ⟨-za, by rw [toAdd_inv, mul_neg, ha]; push_cast; ring⟩ }
  have hdvd : ∀ i, D.order i ∣ Nat.lcm (D.order 0) (D.order 1) := fun i => by
    fin_cases i
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  have hlift : ∀ i, finiteLift D i ∈ T.comap (deckCharge D gamma hinv) := fun i => by
    obtain ⟨c, hc⟩ := hdvd i
    have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
    refine ⟨c * gamma (D.vector i), ?_⟩
    change _ * (deckCharge D gamma hinv (finiteLift D i)).toAdd = _
    rw [(deckCharge_values D gamma hinv).2.1 i, hc]
    push_cast
    field_simp
  have htr : ∀ k, translation D (Multiplicative.ofAdd k) ∈ T.comap (deckCharge D gamma hinv) :=
    fun k => ⟨Nat.lcm (D.order 0) (D.order 1) * gamma k, by
      change _ * (deckCharge D gamma hinv _).toAdd = _
      rw [(deckCharge_values D gamma hinv).1 k]
      push_cast
      ring⟩
  obtain ⟨k, w, rfl⟩ := deck_normal_form_exists D x
  have hx := mul_mem (htr k) (Subgroup.list_prod_mem (T.comap (deckCharge D gamma hinv))
    (l := w.toList.map (fun a => finiteLift D a.1 ^ a.2.toAdd.val)) (by
      simp only [List.mem_map]
      rintro _ ⟨a, -, rfl⟩
      exact pow_mem (hlift _) _))
  exact hx

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem affine_coprime_free [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (i : Fin 2)
    (hcop : Int.gcd (gamma (D.vector i)) (D.order i) = 1) :
    (∀ j : ℕ, ∀ x : LatticeTorus K,
      (affineTorusAction D (cyclicGenerator D.order i) ^ j) x = x ↔ D.order i ∣ j) ∧
    orderOf (affineTorusAction D (cyclicGenerator D.order i)) = D.order i ∧
    ¬ IsOfFinOrder (finiteLift D i) := by
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
  have hfix : ∀ j : ℕ, ∀ x : LatticeTorus K,
      (affineTorusAction D (cyclicGenerator D.order i) ^ j) x = x ↔ D.order i ∣ j := by
    intro j x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := torusMk_surjective x
      rw [(finite_affine_iterate D i j y).1] at hx
      have hmem : torusMk (realEquiv (D.linear i ^ j).toAddEquiv y + (j : ℝ) • affineShift D i - y) = 0 := by
        rw [map_sub, hx, sub_self]
      obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 hmem
      have hc := congrArg (realCharacter gamma) hk
      rw [map_sub, map_add, map_smul, realCharacter_realEquiv gamma _ (gamma_pow_invariant (hinv i) j),
        affineShift, map_smul] at hc
      simp only [latticeInclusion_apply, realCharacter_tmul, one_mul, smul_eq_mul,
        add_sub_cancel_left] at hc
      have hz : ((D.order i : ℤ) * gamma k : ℤ) = (j : ℤ) * gamma (D.vector i) := by
        have : ((D.order i : ℤ) * gamma k : ℝ) = ((j : ℤ) * gamma (D.vector i) : ℝ) := by
          push_cast
          rw [hc]
          field_simp
        exact_mod_cast this
      have hd : (D.order i : ℤ) ∣ gamma (D.vector i) * j := ⟨gamma k, by rw [mul_comm _ (j : ℤ), ← hz]⟩
      have := Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_comm]; exact hcop)
      exact_mod_cast this
    · rintro ⟨c, rfl⟩
      rw [pow_mul, (finite_affine_iterate D i 0 0).2, one_pow]
      rfl
  refine ⟨hfix, ?_, ?_⟩
  · have hm := D.order_ge_two i
    rw [orderOf_eq_iff (by omega)]
    refine ⟨(finite_affine_iterate D i 0 0).2, fun j hj hj0 h => ?_⟩
    have := (hfix j 0).1 (by rw [h]; rfl)
    have := Nat.le_of_dvd hj0 this
    omega
  · intro h
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hc := congrArg (fun y => (deckCharge D gamma hinv y).toAdd) hpow
    simp only [map_pow, toAdd_pow, map_one, toAdd_one, nsmul_eq_mul] at hc
    rw [(deckCharge_values D gamma hinv).2.1 i] at hc
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hv : (gamma (D.vector i) : ℝ) = 0 := by
      rcases mul_eq_zero.1 hc with h1 | h1
      · exact absurd h1 hn'
      · rwa [div_eq_zero_iff, or_iff_left h0] at h1
    have hv' : gamma (D.vector i) = 0 := by exact_mod_cast hv
    rw [hv', Int.gcd_zero_left, Int.natAbs_natCast] at hcop
    have := D.order_ge_two i
    omega

theorem affine_diagonal_free [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (i : Fin 2)
    (hcop : Int.gcd (gamma (D.vector i)) (D.order i) = 1)
    {X : Type u} (rho : Equiv.Perm X) (x : X) (t : LatticeTorus K) (j : ℕ)
    (hfix : ((rho ^ j) x,(affineTorusAction D (cyclicGenerator D.order i) ^ j) t) = (x,t)) :
    D.order i ∣ j :=
  ((affine_coprime_free D gamma hinv i hcop).1 j t).1 (congrArg Prod.snd hfix)

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem nsmul_eq_zero_of_free [Module.Free ℤ K] {n : ℕ} (hn : n ≠ 0) {k : K} (h : n • k = 0) :
    k = 0 := by
  let b := Module.Free.chooseBasis ℤ K
  apply b.repr.injective
  ext j
  have := congrArg (fun z => b.repr z j) h
  simp only [map_nsmul, Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    nsmul_eq_mul] at this
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn)

theorem deck_torsion_free [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hinv : ∀ i k, gamma (D.linear i k) = gamma k)
    (hcop : ∀ i, Int.gcd (gamma (D.vector i)) (D.order i) = 1) :
    ∀ x : Deck D, IsOfFinOrder x → x = 1 := by
  have charge0 : ∀ y : Deck D, IsOfFinOrder y → (deckCharge D gamma hinv y).toAdd = 0 := by
    intro y hy
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
    have hc := congrArg (fun y => (deckCharge D gamma hinv y).toAdd) hp
    simp only [map_pow, toAdd_pow, map_one, toAdd_one, nsmul_eq_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_left (by positivity)
  intro x hx
  by_cases h1 : x.base = 1
  · obtain ⟨k, rfl⟩ := deck_translation_of_base D x h1
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    rw [← map_pow, ← ofAdd_nsmul] at hp
    have hk : n • k = 0 := Multiplicative.ofAdd.injective
      ((deckExtension D).inl_injective (hp.trans (map_one _).symm))
    rw [nsmul_eq_zero_of_free (by omega) hk, ofAdd_zero, map_one]
  · exfalso
    have hbase : IsOfFinOrder x.base := (deckProjection D).isOfFinOrder hx
    rcases Monoid.CoprodI.eq_one_or_exists_conj_of_isOfFinOrder x.base hbase with h | ⟨i, a, u, hu⟩
    · exact h1 h
    have : NeZero (D.order i) := ⟨by have := D.order_ge_two i; omega⟩
    have ha : a ≠ 1 := by
      rintro rfl
      apply h1
      rw [hu, map_one, mul_one, mul_inv_cancel]
    obtain ⟨u', hu'⟩ := (deckExtension D).rightHom_surjective u
    set y := u'⁻¹ * x * u' with hy
    have hyfin : IsOfFinOrder y := by
      have := Monoid.CoprodI.isOfFinOrder_conj (u := u'⁻¹) hx
      rwa [inv_inv] at this
    set n := (Multiplicative.toAdd a).val with hn
    have hyb : y.base = cyclicGenerator D.order i ^ n := by
      change u'.base⁻¹ * x.base * u'.base = _
      change u'.base = u at hu'
      rw [hu, hu', ← of_eq_cyclicGenerator_pow]
      group
    obtain ⟨l, hl⟩ := deck_translation_of_base D (y * (finiteLift D i ^ n)⁻¹) (by
      change y.base * (finiteLift D i ^ n).base⁻¹ = 1
      rw [hyb, (finiteLift_pow D i n).1, mul_inv_cancel])
    have hyl : y = translation D (Multiplicative.ofAdd l) * finiteLift D i ^ n := by
      rw [← hl, inv_mul_cancel_right]
    have hc := charge0 y hyfin
    rw [hyl, map_mul, map_pow, toAdd_mul, toAdd_pow, (deckCharge_values D gamma hinv).1 l,
      nsmul_eq_mul, (deckCharge_values D gamma hinv).2.1 i] at hc
    have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
    have hz : ((n : ℤ) * gamma (D.vector i) : ℤ) = (D.order i : ℤ) * (-gamma l) := by
      have : ((n : ℤ) * gamma (D.vector i) : ℝ) = ((D.order i : ℤ) * (-gamma l) : ℝ) := by
        push_cast
        field_simp at hc
        linarith
      exact_mod_cast this
    have hd : (D.order i : ℤ) ∣ gamma (D.vector i) * n := ⟨-gamma l, by rw [mul_comm, hz]⟩
    have hdn := Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_comm]; exact hcop i)
    have hdn' : D.order i ∣ n := by exact_mod_cast hdn
    have hlt : n < D.order i := ZMod.val_lt _
    have hne : n ≠ 0 := by
      rw [hn, Ne, ZMod.val_eq_zero]
      exact ha
    exact hne (Nat.eq_zero_of_dvd_of_lt hdn' hlt)

end MarkedLatticeExtension
