/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Orientation.FourManifold
import Lib.AlgebraicTopology.SingularHomology.Orientation.IntersectionForm
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.GradedCommutativity

/-!
# The unimodular intersection form of a closed oriented four-manifold

For a closed oriented `4`-manifold `M` the intersection pairing
`H^2(M; ℤ) × H^2(M; ℤ) → ℤ`, `(α, β) ↦ ⟨α ∪ β, [M]⟩`, is symmetric (graded commutativity of the
cup product in even degrees) and equals `⟨β, [M] ⌢ α⟩`.  Poincaré duality, the surjectivity of the
evaluation `H^2(M) → Hom(H_2(M), ℤ)` (universal coefficients), the equality of ranks
`b^2 = b_2` and the reflexivity of finitely generated free abelian groups make it unimodular on
`H^2(M) / torsion`, and on `H^2(M)` itself when `H_1(M)` is free (the accepted textbook P38).

## Main results

* `PoincareDuality.intersectionPairing`, `intersectionPairing_apply`,
  `intersectionPairing_symmetric`, `intersectionPairing_bijective`.
* `PoincareDuality.intersectionPairingFree`, `intersectionPairingFree_mk`,
  `intersectionPairingFree_bijective`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3 (Proposition 3.38 and the discussion of
  the cup product pairing)

## Tags

intersection form, unimodular, four-manifold, Poincaré duality
-/

noncomputable section

open Set Function CategoryTheory

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

section IntegralDuals

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {N : Type} [AddCommGroup N] [Module R N]

omit [IsPrincipalIdealRing R] in
/-- Functionals vanish on torsion. -/
theorem dual_apply_eq_zero_of_mem_torsion (f : Module.Dual R N) {x : N}
    (hx : x ∈ Submodule.torsion R N) : f x = 0 := by
  obtain ⟨⟨a, ha⟩, hax⟩ := hx
  have hax' : a • x = 0 := hax
  have h : a * f x = 0 := by
    rw [← smul_eq_mul, ← map_smul, hax', map_zero]
  exact (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero ha)

omit [IsPrincipalIdealRing R] in
/-- Pulling functionals back along `N → N ⧸ torsion` is bijective. -/
theorem dualMap_mkQ_torsion_bijective :
    Bijective (Submodule.torsion R N).mkQ.dualMap := by
  refine ⟨LinearMap.dualMap_injective_of_surjective
    (Submodule.mkQ_surjective (Submodule.torsion R N)), fun f => ?_⟩
  exact ⟨(Submodule.torsion R N).liftQ f fun z hz => dual_apply_eq_zero_of_mem_torsion f hz,
    LinearMap.ext fun z => rfl⟩

variable [Module.Finite R N]

/-- An element of a finitely generated module over a principal ideal domain killed by every
functional is torsion. -/
theorem mem_torsion_of_forall_dual (x : N) (h : ∀ f : Module.Dual R N, f x = 0) :
    x ∈ Submodule.torsion R N := by
  have : Module.Free R (N ⧸ Submodule.torsion R N) := Module.free_of_finite_type_torsion_free'
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (Module.forall_dual_apply_eq_zero_iff R _).mp fun φ => h (φ.comp (Submodule.mkQ _))

/-- **Reflexivity**: every functional on the dual of a finitely generated module over a principal
ideal domain is the evaluation at an element. -/
theorem exists_eq_eval (g : Module.Dual R (Module.Dual R N)) : ∃ x : N, ∀ f, g f = f x := by
  set T := Submodule.torsion R N
  have : Module.Free R (N ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨y, hy⟩ := (Module.bijective_dual_eval R (N ⧸ T)).2 (g.comp T.mkQ.dualMap)
  obtain ⟨x, rfl⟩ := T.mkQ_surjective y
  refine ⟨x, fun f => ?_⟩
  obtain ⟨f', rfl⟩ := (dualMap_mkQ_torsion_bijective (N := N)).2 f
  exact (LinearMap.congr_fun hy f').symm

/-- The torsion submodule has rank zero. -/
theorem finrank_torsion : Module.finrank R (Submodule.torsion R N) = 0 := by
  rw [Module.finrank_eq_zero_iff]
  rintro ⟨x, ⟨a, ha⟩, hax⟩
  exact ⟨a, nonZeroDivisors.ne_zero ha, Subtype.ext (hax : a • x = 0)⟩

/-- The dual of a finitely generated module over a principal ideal domain has the same rank. -/
theorem finrank_dual : Module.finrank R (Module.Dual R N) = Module.finrank R N := by
  set T := Submodule.torsion R N
  have : Module.Free R (N ⧸ T) := Module.free_of_finite_type_torsion_free'
  rw [← (LinearEquiv.ofBijective _ (dualMap_mkQ_torsion_bijective (N := N))).finrank_eq,
    Module.finrank_linearMap_self, ← T.finrank_quotient_add_finrank, finrank_torsion, add_zero]

/-- A surjection from a finitely generated module onto the dual of a module of the same rank has
torsion kernel. -/
theorem ker_le_torsion_of_surjective {H : Type} [AddCommGroup H] [Module R H] [Module.Finite R H]
    (E : H →ₗ[R] Module.Dual R N) (hE : Surjective E)
    (hr : Module.finrank R H = Module.finrank R N) :
    LinearMap.ker E ≤ Submodule.torsion R H := by
  have h := (LinearMap.ker E).finrank_quotient_add_finrank
  rw [(E.quotKerEquivOfSurjective hE).finrank_eq, finrank_dual, hr] at h
  have h0 : Module.finrank R (LinearMap.ker E) = 0 := by omega
  intro x hx
  obtain ⟨a, ha, hax⟩ := Module.finrank_eq_zero_iff.mp h0 ⟨x, hx⟩
  exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, congrArg Subtype.val hax⟩

end IntegralDuals
/-! ### Pairings into the dual of a finitely generated abelian group -/

section Evaluation

variable {H N : Type} [AddCommGroup H] [AddCommGroup N]

/-- If every value `E β x` vanishes and `E` is onto the dual, `x` is torsion. -/
theorem exists_zsmul_eq_zero_of_forall_eval [Module.Finite ℤ N] (E : H →+ (N →+ ℤ))
    (hE : Surjective E) (x : N) (hx : ∀ β, E β x = 0) : ∃ a : ℤ, a ≠ 0 ∧ a • x = 0 := by
  obtain ⟨⟨a, ha⟩, hax⟩ := mem_torsion_of_forall_dual (R := ℤ) x fun f => by
    obtain ⟨β, hβ⟩ := hE f.toAddMonoidHom
    rw [← hx β, hβ]
    rfl
  exact ⟨a, nonZeroDivisors.ne_zero ha, hax⟩

/-- If `E : H → Hom(N, ℤ)` is onto and `H`, `N` are finitely generated of the same rank, every
functional on `H` is evaluation of `E` at an element of `N`. -/
theorem exists_eq_eval_of_surjective [Module.Finite ℤ H] [Module.Finite ℤ N] (E : H →+ (N →+ ℤ))
    (hE : Surjective E) (hr : Module.finrank ℤ H = Module.finrank ℤ N) (g : H →+ ℤ) :
    ∃ x : N, ∀ β, g β = E β x := by
  let E' : H →ₗ[ℤ] Module.Dual ℤ N := (addMonoidHomLequivInt ℤ).toLinearMap ∘ₗ E.toIntLinearMap
  have hE' : Surjective E' := fun f => by
    obtain ⟨β, hβ⟩ := hE f.toAddMonoidHom
    exact ⟨β, LinearMap.ext fun x => congrArg (fun F : N →+ ℤ => F x) hβ⟩
  have hker := ker_le_torsion_of_surjective E' hE' hr
  have hle : LinearMap.ker E' ≤ LinearMap.ker g.toIntLinearMap := fun α hα =>
    dual_apply_eq_zero_of_mem_torsion g.toIntLinearMap (hker hα)
  let G : Module.Dual ℤ (Module.Dual ℤ N) :=
    ((LinearMap.ker E').liftQ g.toIntLinearMap hle) ∘ₗ
      (E'.quotKerEquivOfSurjective hE').symm.toLinearMap
  obtain ⟨x, hx⟩ := exists_eq_eval G
  refine ⟨x, fun β => ?_⟩
  have hG : G (E' β) = g β := by
    have : (E'.quotKerEquivOfSurjective hE').symm (E' β) = Submodule.Quotient.mk β :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    change (LinearMap.ker E').liftQ g.toIntLinearMap hle
      ((E'.quotKerEquivOfSurjective hE').symm (E' β)) = g β
    rw [this]
    rfl
  rw [← hG, hx]
  rfl

end Evaluation


section Pairing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  [CompactSpace M]

/-- The additive form of the intersection pairing. -/
def intersectionPairingHom (μ : Orientation M 4) :
    SingularCohomology M 2 →+ (SingularCohomology M 2 →+ ℤ) :=
  AddMonoidHom.mk' (fun α => AddMonoidHom.mk'
      (fun β => (cohomologyEvaluation intCoeff (chains M) 3).hom (cupProduct M 2 2 4 rfl α β)
        (fundamentalClass (by decide) μ))
      (fun β β' => by rw [map_add, map_add]; rfl))
    (fun α α' => AddMonoidHom.ext fun β => by
      change (cohomologyEvaluation intCoeff (chains M) 3).hom (cupProduct M 2 2 4 rfl (α + α') β)
          (fundamentalClass (by decide) μ) = _
      rw [map_add, AddMonoidHom.add_apply, map_add]
      rfl)

/-- **The intersection pairing** `(α, β) ↦ ⟨α ∪ β, [M]⟩` on `H^2(M; ℤ)`. -/
def intersectionPairing (μ : Orientation M 4) :
    SingularCohomology M 2 →ₗ[ℤ] SingularCohomology M 2 →ₗ[ℤ] ℤ :=
  (addMonoidHomLequivInt ℤ).toLinearMap ∘ₗ (intersectionPairingHom μ).toIntLinearMap

theorem intersectionPairing_apply (μ : Orientation M 4) (α β : SingularCohomology M 2) :
    intersectionPairing μ α β = (cohomologyEvaluation intCoeff (chains M) 3).hom
      (cupProduct M 2 2 4 rfl α β) (fundamentalClass (by decide) μ) :=
  rfl

/-- The intersection pairing is the Kronecker pairing with the Poincaré dual:
`⟨α ∪ β, [M]⟩ = ⟨β, [M] ⌢ α⟩`. -/
theorem intersectionPairing_eq_evaluation (μ : Orientation M 4) (α β : SingularCohomology M 2) :
    intersectionPairing μ α β = (cohomologyEvaluation intCoeff (chains M) 1).hom β
      (absoluteDualityMap (by norm_num) μ 2 2 rfl α) :=
  cohomologyEvaluation_cupProduct_fundamentalClass (n := 3) (by norm_num) μ 2 1 rfl α β

/-- **The intersection pairing is symmetric** (`α ∪ β = (-1)^{2·2} β ∪ α`). -/
theorem intersectionPairing_symmetric (μ : Orientation M 4) (α β : SingularCohomology M 2) :
    intersectionPairing μ α β = intersectionPairing μ β α := by
  rw [intersectionPairing_apply, intersectionPairing_apply]
  congr 1
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ 2 α
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ 2 β
  have h := SingularIntegralCohomology.graded_comm_classes (TopCat.of M) 2 2 4 rfl rfl φ ψ
  have h' : cocycleClass (complex M intCoeff) (2 + 2)
        (SingularIntegralCohomology.cupCocycleOf (TopCat.of M) 2 2 φ ψ) =
      cocycleClass (complex M intCoeff) (2 + 2)
        (SingularIntegralCohomology.cupCocycleOf (TopCat.of M) 2 2 ψ φ) := by
    refine h.trans ?_
    norm_num
  have e1 : cupProduct M 2 2 4 rfl (cocycleClass _ 2 φ) (cocycleClass _ 2 ψ) =
      cocycleClass (complex M intCoeff) (2 + 2)
        (SingularIntegralCohomology.cupCocycleOf (TopCat.of M) 2 2 φ ψ) :=
    SingularIntegralCohomology.cup_cocycleClass (TopCat.of M) 2 2 φ ψ
  have e2 : cupProduct M 2 2 4 rfl (cocycleClass _ 2 ψ) (cocycleClass _ 2 φ) =
      cocycleClass (complex M intCoeff) (2 + 2)
        (SingularIntegralCohomology.cupCocycleOf (TopCat.of M) 2 2 ψ φ) :=
    SingularIntegralCohomology.cup_cocycleClass (TopCat.of M) 2 2 ψ φ
  exact congrArg _ (e1.trans (h'.trans e2.symm))

/-- Torsion classes pair trivially (right argument). -/
theorem intersectionPairing_eq_zero_of_mem_torsion_right (μ : Orientation M 4)
    (α : SingularCohomology M 2) {β : SingularCohomology M 2}
    (hβ : β ∈ Submodule.torsion ℤ (SingularCohomology M 2)) : intersectionPairing μ α β = 0 :=
  dual_apply_eq_zero_of_mem_torsion (intersectionPairing μ α) hβ

/-- Torsion classes pair trivially (left argument). -/
theorem intersectionPairing_eq_zero_of_mem_torsion_left (μ : Orientation M 4)
    {α : SingularCohomology M 2} (hα : α ∈ Submodule.torsion ℤ (SingularCohomology M 2))
    (β : SingularCohomology M 2) : intersectionPairing μ α β = 0 := by
  rw [intersectionPairing_symmetric]
  exact intersectionPairing_eq_zero_of_mem_torsion_right μ β hα

/-- The additive form of the pairing on `H^2(M) / torsion`. -/
def intersectionPairingFreeHom (μ : Orientation M 4) :
    (SingularCohomology M 2 ⧸ Submodule.torsion ℤ (SingularCohomology M 2)) →+
      ((SingularCohomology M 2 ⧸ Submodule.torsion ℤ (SingularCohomology M 2)) →+ ℤ) :=
  QuotientAddGroup.lift (Submodule.torsion ℤ (SingularCohomology M 2)).toAddSubgroup
    (AddMonoidHom.mk'
      (fun α => QuotientAddGroup.lift (Submodule.torsion ℤ (SingularCohomology M 2)).toAddSubgroup
        (intersectionPairing μ α).toAddMonoidHom
        (fun β hβ => intersectionPairing_eq_zero_of_mem_torsion_right μ α hβ))
      (fun α α' => by
        ext β
        induction β using QuotientAddGroup.induction_on with
        | H β => exact LinearMap.congr_fun (map_add (intersectionPairing μ) α α') β))
    (fun α hα => by
      ext β
      induction β using QuotientAddGroup.induction_on with
      | H β => exact intersectionPairing_eq_zero_of_mem_torsion_left μ hα β)

/-- **The intersection pairing on `H^2(M; ℤ) / torsion`.** -/
def intersectionPairingFree (μ : Orientation M 4) :
    (SingularCohomology M 2 ⧸ Submodule.torsion ℤ (SingularCohomology M 2)) →ₗ[ℤ]
      (SingularCohomology M 2 ⧸ Submodule.torsion ℤ (SingularCohomology M 2)) →ₗ[ℤ] ℤ :=
  (addMonoidHomLequivInt ℤ).toLinearMap ∘ₗ (intersectionPairingFreeHom μ).toIntLinearMap

theorem intersectionPairingFree_mk (μ : Orientation M 4) (α β : SingularCohomology M 2) :
    intersectionPairingFree μ ((Submodule.torsion ℤ (SingularCohomology M 2)).mkQ α)
        ((Submodule.torsion ℤ (SingularCohomology M 2)).mkQ β) =
      intersectionPairing μ α β :=
  rfl

end Pairing

/-! ### Unimodularity -/

section Unimodular

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] in
/-- The evaluation `H^2(M) → Hom(H_2(M), ℤ)` is onto (universal coefficients). -/
theorem evaluation_two_surjective :
    Surjective (cohomologyEvaluation intCoeff (chains M) 1).hom := by
  have := LocalUCT.outgoingImage_projective (K := chains M) 2
  exact LocalUCT.cohomologyEvaluation_surjective_of_outgoing_projective (chains M) 1 intCoeff

/-- The data of the unimodularity argument: finite generation and equal ranks. -/
theorem pairing_hypotheses (μ : Orientation M 4) :
    @Module.Finite ℤ ((chains M).homology (1 + 1)) _ _ (AddCommGroup.toIntModule _) ∧
      Module.finrank ℤ (SingularCohomology M 2) =
        @Module.finrank ℤ ((chains M).homology (1 + 1)) _ _ (AddCommGroup.toIntModule _) := by
  have h1 : Module.Finite ℤ ((chains M).homology (1 + 1)) := homology_finite (by norm_num) μ 2
  have h2 : Module.finrank ℤ (SingularCohomology M 2) =
      Module.finrank ℤ ((chains M).homology (1 + 1)) := fourManifold_finrank_cohomology μ 2 2 rfl
  exact ⟨by convert h1; exact Subsingleton.elim _ _,
    by convert h2 using 2; exact Subsingleton.elim _ _⟩

/-- A class whose pairing with everything vanishes is torsion. -/
theorem exists_zsmul_eq_zero_of_intersectionPairing (μ : Orientation M 4)
    (α : SingularCohomology M 2) (h : ∀ β, intersectionPairing μ α β = 0) :
    ∃ a : ℤ, a ≠ 0 ∧ a • α = 0 := by
  obtain ⟨hfin, -⟩ := pairing_hypotheses μ
  obtain ⟨a, ha, hax⟩ := exists_zsmul_eq_zero_of_forall_eval
    (cohomologyEvaluation intCoeff (chains M) 1).hom evaluation_two_surjective
    (absoluteDualityMap (by norm_num) μ 2 2 rfl α)
    (fun β => (intersectionPairing_eq_evaluation μ α β).symm.trans (h β))
  refine ⟨a, ha, ((isPoincareDuality (by norm_num) μ).bijective 2 2 rfl).1 ?_⟩
  rw [map_zsmul, map_zero]
  exact hax

/-- Every functional on `H^2(M)` is a pairing `β ↦ ⟨α ∪ β, [M]⟩`. -/
theorem exists_intersectionPairing_eq (μ : Orientation M 4) (g : SingularCohomology M 2 →+ ℤ) :
    ∃ α : SingularCohomology M 2, ∀ β, intersectionPairing μ α β = g β := by
  obtain ⟨hfin, hr⟩ := pairing_hypotheses μ
  have := cohomology_finite (by norm_num) μ 2
  obtain ⟨x, hx⟩ := exists_eq_eval_of_surjective
    (cohomologyEvaluation intCoeff (chains M) 1).hom evaluation_two_surjective hr g
  obtain ⟨α, rfl⟩ := ((isPoincareDuality (by norm_num) μ).bijective 2 2 rfl).2 x
  exact ⟨α, fun β => (intersectionPairing_eq_evaluation μ α β).trans (hx β).symm⟩

/-- **Unimodularity on `H^2(M) / torsion`** for a closed, path-connected, oriented `4`-manifold. -/
theorem intersectionPairingFree_bijective [PathConnectedSpace M] (μ : Orientation M 4) :
    Function.Bijective (intersectionPairingFree μ) := by
  set T := Submodule.torsion ℤ (SingularCohomology M 2)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨α, rfl⟩ := T.mkQ_surjective x
    obtain ⟨a, ha, hax⟩ := exists_zsmul_eq_zero_of_intersectionPairing μ α fun β => by
      rw [← intersectionPairingFree_mk, hx]
      rfl
    exact (Submodule.Quotient.mk_eq_zero T).mpr ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hax⟩
  · intro g
    obtain ⟨α, hα⟩ := exists_intersectionPairing_eq μ (g.toAddMonoidHom.comp T.mkQ.toAddMonoidHom)
    refine ⟨T.mkQ α, LinearMap.ext fun y => ?_⟩
    obtain ⟨β, rfl⟩ := T.mkQ_surjective y
    exact (intersectionPairingFree_mk μ α β).trans (hα β)

/-- **Unimodularity of the intersection form** of a closed, path-connected, oriented `4`-manifold
with free `H_1`. -/
theorem intersectionPairing_bijective [PathConnectedSpace M] (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1)) :
    Function.Bijective (intersectionPairing μ) := by
  have : Module.IsTorsionFree ℤ (SingularCohomology M 2) := cohomology_succ_isTorsionFree M 1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨a, ha, hax⟩ := exists_zsmul_eq_zero_of_intersectionPairing μ α fun β => by
      rw [hα]
      rfl
    exact (smul_eq_zero.mp hax).resolve_left ha
  · intro g
    obtain ⟨α, hα⟩ := exists_intersectionPairing_eq μ g.toAddMonoidHom
    exact ⟨α, LinearMap.ext hα⟩

end Unimodular

end PoincareDuality
