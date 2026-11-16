/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.GroupTheory.AffineLatticeExtension.Classification

/-!
# Unused transport of free products and integer cancellation

The identification `cyclicCongr` of the free products `ℤ/m₀ * ℤ/m₁` for equal orders with its
generator, heterogeneous-equality, inverse and composition lemmas (Mathlib's `MulEquiv.cast` with
equality elimination), and the cancellation `n • k = 0 → k = 0` of a positive integer on a free
abelian group (`smul_eq_zero` over `ℤ`); nothing uses them.  Moved verbatim from
`Lib.GroupTheory.AffineLatticeExtension.Classification` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`, "Amendment packet 2026-10-26").
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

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

private theorem nsmul_eq_zero_of_free [Module.Free ℤ K] {n : ℕ} (hn : n ≠ 0) {k : K} (h : n • k = 0) :
    k = 0 := by
  let b := Module.Free.chooseBasis ℤ K
  apply b.repr.injective
  ext j
  have := congrArg (fun z => b.repr z j) h
  simp only [map_nsmul, Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    nsmul_eq_mul] at this
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn)

end MarkedLatticeExtension

end

#print axioms MarkedLatticeExtension.cyclicCongr
#print axioms MarkedLatticeExtension.cyclicCongr_generator
#print axioms MarkedLatticeExtension.cyclicCongr_heq
#print axioms MarkedLatticeExtension.cyclicCongr_symm_apply
#print axioms MarkedLatticeExtension.cyclicCongr_trans_apply
#print axioms MarkedLatticeExtension.nsmul_eq_zero_of_free
