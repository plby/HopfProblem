/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Lib.Algebra.Module.FreeIntSubmodule
public import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# Marked lattice extensions and their presentations

A *marked extension* of `ℤ` by an abelian group `K` is an additive extension
`0 → K → L → ℤ → 0` together with a group `G` acting on `L` by integral automorphisms which
preserve the charge `L → ℤ` and restrict to an action on `K`, and a family of marked vectors of
`L`. A *presentation* is the corresponding coordinate datum: an action `R` on `K`, a
crossed-homomorphism (cocycle) `η : G → K`, integer charges and kernel coordinates of the marks.

Choosing a vector `s` of charge one splits `L = K ⊕ ℤ s`; in these coordinates
`g (k, n) = (R g k + n η g, n)` (`extract`), and conversely every presentation defines the
triangular action on `K × ℤ` (`reconstruct`). The two constructions are mutually inverse up to
the explicit marked isomorphism `reconstructionIso`.
-/

@[expose] public noncomputable section

namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The integral linear automorphisms of an abelian group. -/
abbrev Aut (K : Type u) [AddCommGroup K] := K ≃ₗ[ℤ] K

/-- A marked extension: an extension `0 → K → L → ℤ → 0` with compatible actions of `G` on the
kernel and on the total group, a charge-preserving total action, and a family of marks. -/
structure MarkedExtension (G K L I : Type u) [Group G] [AddCommGroup K]
    [AddCommGroup L] extends AddGroupExtension K L ℤ where
  R : G →* Aut K
  A : G →* Aut L
  inl_equivariant : ∀ g k, A g (inl k) = inl (R g k)
  charge_invariant : ∀ g x, rightHom (A g x) = rightHom x
  mark : I → L

/-- A presentation: an action on `K`, a cocycle `η` for it, and the charges and kernel
coordinates of the marks. -/
structure Presentation (G K I : Type u) [Group G] [AddCommGroup K] where
  R : G →* Aut K
  eta : G → K
  cocycle : ∀ g h, eta (g * h) = eta g + R g (eta h)
  charge : I → ℤ
  mark : I → K

/-- An isomorphism of marked extensions over the same group and index set. -/
structure MarkedIso {G K L K' L' I : Type u} [Group G]
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup K'] [AddCommGroup L']
    (E : MarkedExtension G K L I) (E' : MarkedExtension G K' L' I) where
  kernelEquiv : K ≃+ K'
  totalEquiv : L ≃+ L'
  inl_comm : ∀ k, totalEquiv (E.inl k) = E'.inl (kernelEquiv k)
  charge_comm : ∀ x, E'.rightHom (totalEquiv x) = E.rightHom x
  action_comm : ∀ g x, totalEquiv (E.A g x) = E'.A g (totalEquiv x)
  mark_comm : ∀ i, totalEquiv (E.mark i) = E'.mark i

end MarkedLatticeExtension

namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The restriction of a charge-preserving action to the kernel of the charge. -/
def kernelAction (A : G →* Aut L) (gamma : L →+ ℤ)
    (h : ∀ g x, gamma (A g x) = gamma x) : G →* Aut gamma.ker where
  toFun g :=
    { toFun := fun k => ⟨A g k, by rw [AddMonoidHom.mem_ker, h]; exact k.2⟩
      invFun := fun k => ⟨(A g).symm k, by
        rw [AddMonoidHom.mem_ker, ← h g, LinearEquiv.apply_symm_apply]; exact k.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun n a => by ext; simp
      left_inv := fun k => by ext; simp
      right_inv := fun k => by ext; simp }
  map_one' := by ext; simp
  map_mul' := fun g g' => by ext; simp

theorem kernelAction_apply (A : G →* Aut L) (gamma : L →+ ℤ)
    (h : ∀ g x, gamma (A g x) = gamma x) (g : G) (k : gamma.ker) :
    (kernelAction A gamma h g k : L) = A g k := rfl

/-- The additive splitting `K × ℤ ≃ L`, `(k, n) ↦ k + n s`, along a vector `s` of charge one. -/
def splitEquiv (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) :
    (K × ℤ) ≃+ L :=
  AddEquiv.ofBijective
    ({ toFun := fun x => E.inl x.1 + x.2 • s
       map_zero' := by simp
       map_add' := fun x y => by simp [add_smul]; abel } : K × ℤ →+ L) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨k, n⟩ hkn
      change E.inl k + n • s = 0 at hkn
      have hn : n = 0 := by
        have := congrArg E.rightHom hkn
        simpa [AddGroupExtension.rightHom_inl, hs] using this
      subst hn
      simp only [zero_smul, add_zero] at hkn
      have hk : k = 0 := E.inl_injective (by simpa using hkn)
      simp [hk]
    · intro x
      have hmem : x - E.rightHom x • s ∈ E.rightHom.ker := by
        simp [AddMonoidHom.mem_ker, hs]
      rw [← E.range_inl_eq_ker_rightHom] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨(k, E.rightHom x), by change E.inl k + _ = x; rw [hk]; abel⟩)

theorem splitEquiv_apply (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (k : K) (n : ℤ) :
    splitEquiv E s hs (k,n) = E.inl k + n • s := rfl

theorem splitEquiv_symm (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (x : L) :
    ((splitEquiv E s hs).symm x).2 = E.rightHom x ∧
    E.inl ((splitEquiv E s hs).symm x).1 = x - E.rightHom x • s := by
  set y := (splitEquiv E s hs).symm x with hy
  have hx : x = E.inl y.1 + y.2 • s := by
    rw [← splitEquiv_apply E s hs, hy]; simp
  have h2 : E.rightHom x = y.2 := by
    rw [hx]; simp [AddGroupExtension.rightHom_inl, hs]
  refine ⟨h2.symm, ?_⟩
  rw [h2, hx]; abel

theorem kernel_lattice (E : MarkedExtension G K L I)
    [Module.Free ℤ L] [Module.Finite ℤ L] :
    Module.Free ℤ K ∧ Module.Finite ℤ K ∧
    Module.finrank ℤ L = Module.finrank ℤ K + 1 := by
  let f : K →ₗ[ℤ] L := E.inl.toIntLinearMap
  have hf : Function.Injective f := E.inl_injective
  let e : K ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f hf
  have : Module.Free ℤ (LinearMap.range f) :=
    Module.FreeIntSubmodule.submodule_free_int (LinearMap.range f)
  have hfree : Module.Free ℤ K := Module.Free.of_equiv e.symm
  have hfin : Module.Finite ℤ K := Module.Finite.of_injective f hf
  refine ⟨hfree, hfin, ?_⟩
  obtain ⟨s, hs⟩ := E.rightHom_surjective 1
  let e' : (K × ℤ) ≃ₗ[ℤ] L := (splitEquiv E s hs).toIntLinearEquiv
  rw [← e'.finrank_eq, Module.finrank_prod, Module.finrank_self]

end MarkedLatticeExtension

namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The coordinates of a marked extension in the splitting along a vector `s` of charge one:
the restricted action, the cocycle `η g = g s - s`, and the charges and kernel coordinates of
the marks. -/
def extract (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) :
    Presentation G K I where
  R := E.R
  eta g := ((splitEquiv E s hs).symm (E.A g s)).1
  cocycle g h := by
    have key : ∀ g, E.inl ((splitEquiv E s hs).symm (E.A g s)).1 = E.A g s - s := fun g => by
      rw [(splitEquiv_symm E s hs _).2, E.charge_invariant, hs, one_smul]
    apply E.inl_injective
    rw [map_add, ← E.inl_equivariant, key, key, key, map_mul, LinearEquiv.mul_apply, map_sub]
    abel
  charge i := E.rightHom (E.mark i)
  mark i := ((splitEquiv E s hs).symm (E.mark i)).1

theorem extract_equations (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) :
    (∀ g, E.inl ((extract E s hs).eta g) = E.A g s - s) ∧
    (∀ i, E.inl ((extract E s hs).mark i) = E.mark i - E.rightHom (E.mark i) • s) ∧
    (extract E s hs).eta 1 = 0 ∧
    (∀ g, (extract E s hs).eta g⁻¹ = -E.R g⁻¹ ((extract E s hs).eta g)) ∧
    (∀ g k n, (splitEquiv E s hs).symm (E.A g (splitEquiv E s hs (k,n))) =
      (E.R g k + n • (extract E s hs).eta g,n)) := by
  have key : ∀ g, E.inl ((extract E s hs).eta g) = E.A g s - s := fun g => by
    change E.inl ((splitEquiv E s hs).symm (E.A g s)).1 = _
    rw [(splitEquiv_symm E s hs _).2, E.charge_invariant, hs, one_smul]
  refine ⟨key, fun i => (splitEquiv_symm E s hs _).2, ?_, ?_, ?_⟩
  · apply E.inl_injective
    rw [key, map_one]; simp
  · intro g
    have hc := (extract E s hs).cocycle g⁻¹ g
    rw [inv_mul_cancel] at hc
    have h1 : (extract E s hs).eta 1 = 0 := by
      apply E.inl_injective; rw [key, map_one]; simp
    rw [h1] at hc
    change _ = -(extract E s hs).R g⁻¹ _
    exact eq_neg_of_add_eq_zero_left hc.symm
  · intro g k n
    rw [AddEquiv.symm_apply_eq, splitEquiv_apply, splitEquiv_apply]
    simp only [map_add, map_zsmul, E.inl_equivariant, key, smul_sub]
    abel

theorem extract_charge (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (i : I) :
    (extract E s hs).charge i = E.rightHom (E.mark i) := rfl

end MarkedLatticeExtension

namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The triangular automorphism `(k, n) ↦ (R k + n η, n)` of `K × ℤ`. -/
def triangular (R : Aut K) (eta : K) : Aut (K × ℤ) where
  toFun x := (R x.1 + x.2 • eta, x.2)
  invFun x := (R.symm (x.1 - x.2 • eta), x.2)
  map_add' x y := by ext <;> simp [add_smul]; abel
  map_smul' n x := by ext <;> simp [smul_add, mul_smul]
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- The marked extension `0 → K → K × ℤ → ℤ → 0` with the triangular action defined by a
presentation. -/
def reconstruct (P : Presentation G K I) : MarkedExtension G K (K × ℤ) I where
  inl := AddMonoidHom.inl K ℤ
  rightHom := AddMonoidHom.snd K ℤ
  inl_injective := fun a b h => by simpa using congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨k, n⟩
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.coe_snd]
    constructor
    · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm
    · rintro (rfl : n = 0); exact ⟨k, rfl⟩
  rightHom_surjective := fun n => ⟨(0, n), rfl⟩
  R := P.R
  A :=
    { toFun := fun g => triangular (P.R g) (P.eta g)
      map_one' := by
        have h1 : P.eta 1 = 0 := by
          have := P.cocycle 1 1
          simp only [mul_one, map_one] at this
          simpa using this
        ext x <;> simp [triangular, h1]
      map_mul' := fun g h => by
        ext x <;> simp [triangular, P.cocycle, smul_add]
        abel }
  inl_equivariant g k := by
    change (P.R g k + (0 : ℤ) • P.eta g, (0 : ℤ)) = (P.R g k, 0); simp
  charge_invariant g x := rfl
  mark i := (P.mark i, P.charge i)

theorem reconstruct_apply (P : Presentation G K I) (g : G) (x : K × ℤ) :
    (reconstruct P).A g x = (P.R g x.1 + x.2 • P.eta g, x.2) := rfl

theorem reconstruct_lattice (P : Presentation G K I)
    [Module.Free ℤ K] [Module.Finite ℤ K] :
    Module.Free ℤ (K × ℤ) ∧ Module.Finite ℤ (K × ℤ) :=
  ⟨inferInstance, inferInstance⟩

theorem triangular_apply (A : Aut K) (eta : K) (x : K × ℤ) :
    triangular A eta x = (A x.1 + x.2 • eta,x.2) := rfl

theorem triangular_symm_apply (A : Aut K) (eta : K) (x : K × ℤ) :
    (triangular A eta).symm x = (A.symm (x.1 - x.2 • eta),x.2) := rfl

theorem reconstruct_data (P : Presentation G K I) (k : K) (x : K × ℤ) (i : I) :
    (reconstruct P).inl k = (k,0) ∧ (reconstruct P).rightHom x = x.2 ∧
    (reconstruct P).mark i = (P.mark i,P.charge i) :=
  ⟨rfl, rfl, rfl⟩

end MarkedLatticeExtension

namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The marked isomorphism from the reconstruction of the extracted presentation back to the
marked extension, given by the splitting `(k, n) ↦ k + n s`. -/
def reconstructionIso (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) : MarkedIso (reconstruct (extract E s hs)) E where
  kernelEquiv := AddEquiv.refl K
  totalEquiv := splitEquiv E s hs
  inl_comm k := by
    change splitEquiv E s hs (k, 0) = E.inl k
    simp [splitEquiv_apply]
  charge_comm x := by
    obtain ⟨k, n⟩ := x
    change E.rightHom (E.inl k + n • s) = n
    simp [hs]
  action_comm g x := by
    have h5 := (extract_equations E s hs).2.2.2.2 g x.1 x.2
    rw [AddEquiv.symm_apply_eq] at h5
    exact h5.symm
  mark_comm i := by
    change splitEquiv E s hs (((splitEquiv E s hs).symm (E.mark i)).1,
      E.rightHom (E.mark i)) = E.mark i
    rw [← (splitEquiv_symm E s hs (E.mark i)).1]
    exact (splitEquiv E s hs).apply_symm_apply _

theorem extract_reconstruct (P : Presentation G K I) :
    extract (reconstruct P) (0,1) rfl = P := by
  have hsymm : ∀ x : K × ℤ, ((splitEquiv (reconstruct P) (0,1) rfl).symm x).1 = x.1 := by
    intro x
    have h := congrArg Prod.fst (splitEquiv_symm (reconstruct P) (0,1) rfl x).2
    simp only [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero] at h
    exact h
  obtain ⟨R', eta, hc, charge, mark⟩ := P
  simp only [extract, hsymm, reconstruct_apply]
  simp only [one_smul, map_zero, zero_add, Presentation.mk.injEq]
  exact ⟨rfl, trivial, rfl, rfl⟩

end MarkedLatticeExtension
