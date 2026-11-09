/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib

/-!
# The total complex of a cyclic resolution, and finite truncations

For a finite cyclic group `G = ⟨g⟩` and a cochain complex `A` of integral representations, the
periodic resolution `P` of `ℤ` gives the bicomplex `Hom_G(P_p, A^q)` (`cyclicResolutionBicomplex`),
whose total complex computes the equivariant cohomology (the accepted textbook P46a).  Its
horizontal differential is precomposition with the resolution and its vertical differential is
postcomposition with `A`; with the sign convention `ε(p, q) = (-1)^p`.  Every `P_p` is `ℤ[G]`, so
the terms are the `A^q` and the total complex has finitely generated free terms when `A` does.

A cochain complex of finitely generated free abelian groups agrees, in degrees `≤ N + 1` and in
cohomology up to degree `N`, with a complex vanishing above `N + 1` (`exists_finite_truncation`),
obtained by dividing out the terms above `N + 1`.

## Main results

* `FiniteCyclicTotal.cyclicResolutionBicomplex`, `cyclicResolution_horizontal`,
  `cyclicResolution_vertical`, `cyclicResolution_total_finite`, `cyclicResolution_total_free`.
* `FiniteCyclicTotal.exists_finite_truncation`.

## Tags

total complex, finite cyclic group, truncation
-/

open CategoryTheory

@[expose] public noncomputable section

namespace FiniteCyclicTotal

/-- The sign convention `ε'(i) = (-1)^i` of the total complex of an `ℕ × ℕ` bicomplex. -/
instance natTensorSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) := by
  exact
    { ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
      rel_add := by intro p q r (hpq : p + 1 = q); change p + r + 1 = q + r; omega
      add_rel := by intro p q r (hpq : p + 1 = q); change r + p + 1 = r + q; omega
      ε'_succ := by
        rintro p _ rfl
        change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
        simp [pow_succ] }

/-- The sign of the second differential in the total complex is `(-1)^p`. -/
theorem natTotal_sign (p q : ℕ) :
    ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) =
      (-1 : ℤˣ) ^ p :=
  rfl

variable {G : Type} [CommGroup G] [Fintype G]

/-- The bicomplex `Hom_G(P_p, A^q)` of the periodic resolution `P` of `ℤ` and a cochain complex
of representations `A`. -/
def cyclicResolutionBicomplex (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) :
    HomologicalComplex₂ (ModuleCat ℤ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (((linearYoneda ℤ (Rep ℤ G)).flip.mapBifunctorHomologicalComplex (ComplexShape.up ℕ)
    (ComplexShape.up ℕ)).obj (Rep.FiniteCyclicGroup.resolution ℤ g hg).complex.op).obj A

/-- The terms of the bicomplex are the `G`-maps `P_p → A^q`. -/
def cyclicResolutionTermIso (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (p q : ℕ) :
    ((cyclicResolutionBicomplex g hg A).X p).X q ≅
      ModuleCat.of ℤ (((Rep.FiniteCyclicGroup.resolution ℤ g hg).complex).X p ⟶ A.X q) :=
  Iso.refl _

/-- The horizontal differential is precomposition with the differential of the resolution. -/
theorem cyclicResolution_horizontal (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (p q : ℕ)
    (x : ((cyclicResolutionBicomplex g hg A).X p).X q) :
    (cyclicResolutionTermIso g hg A (p + 1) q).hom
        (((cyclicResolutionBicomplex g hg A).d p (p + 1)).f q x) =
      ((Rep.FiniteCyclicGroup.resolution ℤ g hg).complex).d (p + 1) p ≫
        (cyclicResolutionTermIso g hg A p q).hom x :=
  rfl

/-- The vertical differential is postcomposition with the differential of `A`. -/
theorem cyclicResolution_vertical (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (p q : ℕ)
    (x : ((cyclicResolutionBicomplex g hg A).X p).X q) :
    (cyclicResolutionTermIso g hg A p (q + 1)).hom
        (((cyclicResolutionBicomplex g hg A).X p).d q (q + 1) x) =
      (cyclicResolutionTermIso g hg A p q).hom x ≫ A.d q (q + 1) :=
  rfl

/-- Finiteness does not depend on the (unique) integral module structure. -/
theorem finite_int_congr {M : Type*} [AddCommGroup M] (i₁ i₂ : Module ℤ M)
    (h : @Module.Finite ℤ M _ _ i₁) : @Module.Finite ℤ M _ _ i₂ := by
  rw [Subsingleton.elim i₂ i₁]
  exact h

/-- Freeness does not depend on the (unique) integral module structure. -/
theorem free_int_congr {M : Type*} [AddCommGroup M] (i₁ i₂ : Module ℤ M)
    (h : @Module.Free ℤ M _ _ i₁) : @Module.Free ℤ M _ _ i₂ := by
  rw [Subsingleton.elim i₂ i₁]
  exact h

/-- Every term of the periodic resolution is the left regular representation, so each term of
the bicomplex is `Hom_G(ℤ[G], A^q) ≅ A^q`. -/
def cyclicResolutionTermEquiv (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (p q : ℕ) :
    ((cyclicResolutionBicomplex g hg A).X p).X q ≃+ A.X q :=
  AddEquiv.mk' (Rep.leftRegularHomEquiv (A.X q)).toEquiv (map_add (Rep.leftRegularHomEquiv (A.X q)))

/-- The indices `(p, q)` with `p + q = j`. -/
abbrev TotalIndex (j : ℕ) : Type :=
  ↑((ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) ⁻¹' {j})

instance finite_totalIndex (j : ℕ) : Finite (TotalIndex j) := by
  apply Set.Finite.to_subtype
  apply (Set.finite_Iic (j, j)).subset
  rintro ⟨p, q⟩ (h : p + q = j)
  exact ⟨by change p ≤ j; omega, by change q ≤ j; omega⟩

/-- The total complex in degree `j` is the direct sum of the terms with `p + q = j`. -/
def totalXEquiv (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (j : ℕ) :
    ((cyclicResolutionBicomplex g hg A).total (ComplexShape.up ℕ)).X j ≃ₗ[ℤ]
      DirectSum (TotalIndex j) fun i => ((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2 :=
  (ModuleCat.coprodIsoDirectSum _).toLinearEquiv

/-- The total complex has finitely generated terms when `A` does. -/
theorem cyclicResolution_total_finite (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (hfin : ∀ q, Module.Finite ℤ (A.X q))
    (_hfree : ∀ q, Module.Free ℤ (A.X q)) (j : ℕ) :
    Module.Finite ℤ (((cyclicResolutionBicomplex g hg A).total (ComplexShape.up ℕ)).X j) := by
  have : ∀ i : TotalIndex j,
      Module.Finite ℤ (((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) := fun i => by
    have h := finite_int_congr _ (AddCommGroup.toIntModule _) (hfin i.1.2)
    exact finite_int_congr _ _
      (Module.Finite.equiv (cyclicResolutionTermEquiv g hg A i.1.1 i.1.2).symm.toIntLinearEquiv)
  have hd : Module.Finite ℤ
      (DirectSum (TotalIndex j) fun i => ((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) :=
    @Module.Finite.instDirectSum ℤ (TotalIndex j) _ _
      (fun i => ((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) _ _ this
  exact Module.Finite.equiv (totalXEquiv g hg A j).symm

/-- The total complex has free terms when `A` does. -/
theorem cyclicResolution_total_free (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (A : CochainComplex (Rep ℤ G) ℕ) (_hfin : ∀ q, Module.Finite ℤ (A.X q))
    (hfree : ∀ q, Module.Free ℤ (A.X q)) (j : ℕ) :
    Module.Free ℤ (((cyclicResolutionBicomplex g hg A).total (ComplexShape.up ℕ)).X j) := by
  have : ∀ i : TotalIndex j,
      Module.Free ℤ (((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) := fun i => by
    have h := free_int_congr _ (AddCommGroup.toIntModule _) (hfree i.1.2)
    exact free_int_congr _ _
      (Module.Free.of_equiv (cyclicResolutionTermEquiv g hg A i.1.1 i.1.2).symm.toIntLinearEquiv)
  have hd : Module.Free ℤ
      (DirectSum (TotalIndex j) fun i => ((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) :=
    @Module.Free.directSum ℤ _ (TotalIndex j)
      (fun i => ((cyclicResolutionBicomplex g hg A).X i.1.1).X i.1.2) _ _ this
  exact Module.Free.of_equiv (totalXEquiv g hg A j).symm

/-! ### Finite truncation -/

section Truncation

attribute [-instance] AddCommGroup.toIntModule

variable (C : CochainComplex (ModuleCat ℤ) ℕ) (N : ℕ)

open scoped Classical in
/-- The terms killed by the truncation: everything above degree `N + 1`. -/
def truncKilled (q : ℕ) : Submodule ℤ (C.X q) := if q ≤ N + 1 then ⊥ else ⊤

theorem truncKilled_le (q : ℕ) :
    truncKilled C N q ≤ (truncKilled C N (q + 1)).comap (C.d q (q + 1)).hom := by
  unfold truncKilled
  split_ifs with h1 h2
  · exact bot_le
  · exact bot_le
  · omega
  · rw [Submodule.comap_top]

theorem truncKilled_eq_bot {q : ℕ} (hq : q ≤ N + 1) : truncKilled C N q = ⊥ := by
  unfold truncKilled
  rw [if_pos hq]

theorem truncKilled_eq_top {q : ℕ} (hq : N + 1 < q) : truncKilled C N q = ⊤ := by
  unfold truncKilled
  rw [if_neg (by omega)]

/-- The terms of the truncation, `C^q / (killed part)`. -/
abbrev truncObj (q : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (C.X q ⧸ truncKilled C N q)

/-- The differential of the truncation. -/
def truncD (q : ℕ) : truncObj C N q ⟶ truncObj C N (q + 1) :=
  ModuleCat.ofHom ((truncKilled C N q).mapQ (truncKilled C N (q + 1)) (C.d q (q + 1)).hom
    (truncKilled_le C N q))

theorem truncD_mk (q : ℕ) (x : C.X q) :
    (truncD C N q).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((C.d q (q + 1)).hom x) :=
  rfl

/-- The truncation `C^{≤ N+1}` (the terms above `N + 1` replaced by `0`), as a quotient
complex. -/
def trunc : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (truncObj C N) (truncD C N)
    (fun q => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      change (truncD C N (q + 1)).hom ((truncD C N q).hom (Submodule.Quotient.mk x)) = 0
      rw [truncD_mk, truncD_mk, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
      rfl)))

theorem trunc_d (q : ℕ) : (trunc C N).d q (q + 1) = truncD C N q :=
  CochainComplex.of_d _ _ q

/-- The projection `C → C^{≤ N+1}`, as a linear map in each degree. -/
def truncπf (q : ℕ) : C.X q ⟶ (trunc C N).X q :=
  ModuleCat.ofHom (truncKilled C N q).mkQ

/-- The projection `C → C^{≤ N+1}`. -/
def truncπ : C ⟶ trunc C N where
  f q := truncπf C N q
  comm' i j (hij : i + 1 = j) := by
    subst hij
    rw [trunc_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

theorem truncπ_surjective (q : ℕ) : Function.Surjective ((truncπ C N).f q).hom :=
  Submodule.mkQ_surjective (truncKilled C N q)

theorem truncπ_bijective {q : ℕ} (hq : q ≤ N + 1) :
    Function.Bijective ((truncπ C N).f q).hom := by
  refine ⟨?_, truncπ_surjective C N q⟩
  intro x y h
  have h' : (Submodule.Quotient.mk x : C.X q ⧸ truncKilled C N q) = Submodule.Quotient.mk y := h
  rw [Submodule.Quotient.eq, truncKilled_eq_bot C N hq, Submodule.mem_bot, sub_eq_zero] at h'
  exact h'

/-- The projection is an isomorphism up to degree `N + 1`. -/
def truncIso {q : ℕ} (hq : q ≤ N + 1) : (trunc C N).X q ≅ C.X q :=
  have : IsIso ((truncπ C N).f q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (truncπ_bijective C N hq)
  (asIso ((truncπ C N).f q)).symm

theorem truncIso_inv {q : ℕ} (hq : q ≤ N + 1) : (truncIso C N hq).inv = (truncπ C N).f q :=
  rfl

/-- **Finite truncation**: a cochain complex of finitely generated free abelian groups agrees up
to degree `N + 1`, and in cohomology up to degree `N`, with one that vanishes above `N + 1`. -/
theorem exists_finite_truncation (hfin : ∀ q, Module.Finite ℤ (C.X q))
    (hfree : ∀ q, Module.Free ℤ (C.X q)) (N : ℕ) :
    ∃ B : CochainComplex (ModuleCat ℤ) ℕ, (∀ q, Module.Finite ℤ (B.X q)) ∧
      (∀ q, Module.Free ℤ (B.X q)) ∧ (∀ q, N + 1 < q → Subsingleton (B.X q)) ∧
      ∃ e : ∀ q, q ≤ N + 1 → (B.X q ≅ C.X q),
        (∀ i j (hi : i ≤ N + 1) (hj : j ≤ N + 1), B.d i j ≫ (e j hj).hom = (e i hi).hom ≫ C.d i j) ∧
        (∀ j, j ≤ N → Nonempty (B.homology j ≅ C.homology j)) := by
  have hiso : ∀ q, q ≤ N + 1 → IsIso ((truncπ C N).f q) := fun q hq =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (truncπ_bijective C N hq)
  refine ⟨trunc C N, fun q => ?_, fun q => ?_, fun q hq => ?_,
    fun q hq => truncIso C N hq, ?_, ?_⟩
  · exact Module.Finite.of_surjective (truncKilled C N q).mkQ (Submodule.mkQ_surjective _)
  · by_cases hq : q ≤ N + 1
    · exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ (truncKilled_eq_bot C N hq)).symm
    · have : Subsingleton ((trunc C N).X q) := by
        change Subsingleton (C.X q ⧸ truncKilled C N q)
        rw [truncKilled_eq_top C N (by omega)]
        infer_instance
      exact Module.Free.of_subsingleton ℤ _
  · change Subsingleton (C.X q ⧸ truncKilled C N q)
    rw [truncKilled_eq_top C N hq]
    infer_instance
  · intro i j hi hj
    show (trunc C N).d i j ≫ (truncIso C N hj).hom = (truncIso C N hi).hom ≫ C.d i j
    rw [← cancel_epi (truncIso C N hi).inv, Iso.inv_hom_id_assoc, ← Category.assoc, truncIso_inv,
      (truncπ C N).comm, Category.assoc, ← truncIso_inv C N hj, Iso.inv_hom_id, Category.comp_id]
  · intro j hj
    have h1 : Epi ((truncπ C N).f ((ComplexShape.up ℕ).prev j)) :=
      (ModuleCat.epi_iff_surjective _).mpr (truncπ_surjective C N _)
    have hnext : (ComplexShape.up ℕ).next j = j + 1 := (ComplexShape.up ℕ).next_eq' rfl
    have h3 : IsIso ((truncπ C N).f ((ComplexShape.up ℕ).next j)) :=
      hiso _ (by rw [hnext]; omega)
    have h2 : IsIso ((truncπ C N).f j) := hiso j (by omega)
    have : IsIso (HomologicalComplex.homologyMap (truncπ C N) j) :=
      ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' _ h1 h2
        (by change Mono ((truncπ C N).f _); infer_instance)
    exact ⟨(asIso (HomologicalComplex.homologyMap (truncπ C N) j)).symm⟩

end Truncation

end FiniteCyclicTotal
