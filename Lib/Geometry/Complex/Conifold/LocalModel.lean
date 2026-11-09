/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.LocalInverse
import Lib.Geometry.Toric.A2.ProjectiveLineHomology
import Lib.Geometry.Complex.Toric.UnitAction

/-!
# The local model of the conifold edge

Let `e₀, e₁, e₂` be an ordered basis of a rank-three lattice and `e₃ = e₁ + e₂ - e₀`. The two
unimodular cones `⟨e₀, e₁, e₂⟩` and `⟨e₁, e₂, e₃⟩` meet along the edge `⟨e₁, e₂⟩`.

* The second ray basis `(e₁, e₂, e₃)` and its dual basis (`secondRayBasis`, `secondDualBasis`);
  the change of basis has determinant `-1`.
* The two character charts `ℂ³ ≃ σ` of the two cones, by monomials in the respective ray bases
  (`firstCharacterChart`, `secondCharacterChart`).
* The exact gluing `(z, a, b) ↦ (z⁻¹, z a, z b)` on `z ≠ 0` (`transition`), the two-chart complex
  threefold it defines (`TwoChartSpace`, `twoChartAtlas`, `twoChartManifold`), and its identification
  with the toric space of the two-cone subfan and with an open subspace of the ambient toric space
  (`commonFaceEquality`, `twoConeSubfanHomeomorph`, `ambientTwoConeMap`).
* The tautological line bundle `O(-1)` over `ℙ¹` and the sum `O(-1) ⊕ O(-1)` with their two-chart
  atlases (`tautologicalAtlas`, `tautologicalSumAtlas`), the identification of the two-chart
  threefold with `O(-1) ⊕ O(-1)`, and its compact zero section.
* The holomorphic normal bundle `s*TM / Ts` of a holomorphic curve `s : ℙ¹ → M` with injective
  differential in a complex threefold (`sectionNormalAtlas`), normal bundle isomorphisms with
  `O(-1) ⊕ O(-1)` for the zero section (`originalNormalIso`) and for its image under a holomorphic
  open embedding (`transportedNormalIso`).
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius
universe u v w t

namespace ComplexGeometry.Conifold

section RayBasis

variable {N : Type u} [AddCommGroup N] [Module ℤ N]

/-- The linear map sending the basis vector `e i` to `f i`. -/
def basisLinear (e : Module.Basis (Fin 3) ℤ N) (f : Fin 3 → N) : N →ₗ[ℤ] N :=
  (Fintype.linearCombination ℤ f).comp e.equivFun.toLinearMap

theorem basisLinear_basis (e : Module.Basis (Fin 3) ℤ N) (f : Fin 3 → N) (i : Fin 3) :
    basisLinear e f (e i) = f i := by
  simp only [basisLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_self,
    Fintype.linearCombination_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg (Ne.symm hb)]; exact @zero_smul ℤ N _ _ (MulActionWithZero.toSMulWithZero ℤ N) (f b))
    (by simp)]
  rw [if_pos rfl]
  exact @one_smul ℤ N _ Module.toDistribMulAction.toMulAction (f i)

/-- The automorphism of the lattice sending the basis `(e₀, e₁, e₂)` to `(e₁, e₂, e₁ + e₂ - e₀)`. -/
def secondRayEquiv (e : Module.Basis (Fin 3) ℤ N) : N ≃ₗ[ℤ] N :=
  LinearEquiv.ofLinear (basisLinear e ![e 1, e 2, e 1 + e 2 - e 0])
    (basisLinear e ![e 0 + e 1 - e 2, e 0, e 1])
    (e.ext fun i => by
      fin_cases i <;> simp [basisLinear_basis, map_add, map_sub])
    (e.ext fun i => by
      fin_cases i <;> simp [basisLinear_basis, map_add, map_sub])

theorem secondRayEquiv_apply (e : Module.Basis (Fin 3) ℤ N) (i : Fin 3) :
    secondRayEquiv e (e i) = ![e 1, e 2, e 1 + e 2 - e 0] i := by
  simp [secondRayEquiv, basisLinear_basis]

theorem secondRayEquiv_symm_apply (e : Module.Basis (Fin 3) ℤ N) (i : Fin 3) :
    (secondRayEquiv e).symm (e i) = ![e 0 + e 1 - e 2, e 0, e 1] i := by
  simp [secondRayEquiv, basisLinear_basis]

/-- The ordered ray basis `(e₁, e₂, e₁ + e₂ - e₀)` of the second cone. -/
def secondRayBasis {N : Type u} [AddCommGroup N] [Module ℤ N]
    (e : Module.Basis (Fin 3) ℤ N) : Module.Basis (Fin 3) ℤ N :=
  e.map (secondRayEquiv e)

/-- The values of the second ray basis; its change of basis from `e` has determinant `-1`. -/
theorem secondRayBasis_values {N : Type u} [AddCommGroup N] [Module ℤ N]
    (e : Module.Basis (Fin 3) ℤ N) :
    secondRayBasis e 0 = e 1 ∧ secondRayBasis e 1 = e 2 ∧
    secondRayBasis e 2 = e 1 + e 2 - e 0 ∧
    (e.toMatrix (secondRayBasis e)).det = -1 := by
  have hv : ∀ i, secondRayBasis e i = ![e 1, e 2, e 1 + e 2 - e 0] i := fun i => by
    simp only [secondRayBasis, Module.Basis.map_apply, secondRayEquiv_apply]
  refine ⟨hv 0, hv 1, hv 2, ?_⟩
  rw [Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, hv]
  simp [map_sub, map_add]

/-- The dual basis of the second cone is `(m₀ + m₁, m₀ + m₂, -m₀)`. -/
theorem secondDualBasis {N : Type u} [AddCommGroup N] [Module ℤ N]
    (e : Module.Basis (Fin 3) ℤ N) :
    (secondRayBasis e).coord 0 = e.coord 0 + e.coord 1 ∧
    (secondRayBasis e).coord 1 = e.coord 0 + e.coord 2 ∧
    (secondRayBasis e).coord 2 = -e.coord 0 := by
  have hc : ∀ i j, (secondRayBasis e).coord i (e j) =
      e.repr (![e 0 + e 1 - e 2, e 0, e 1] j) i := by
    intro i j
    simp only [secondRayBasis, Module.Basis.coord_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, secondRayEquiv_symm_apply]
  refine ⟨e.ext fun j => ?_, e.ext fun j => ?_, e.ext fun j => ?_⟩ <;>
    rw [hc] <;> fin_cases j <;> simp [map_sub, map_add]

end RayBasis

/-- The exact gluing `(z, a, b) ↦ (z⁻¹, z a, z b)` of the two affine charts. -/
def transition (x : Fin 3 → ℂ) : Fin 3 → ℂ := ![(x 0)⁻¹, x 0*x 1, x 0*x 2]

/-- The gluing is an involution on `z ≠ 0`. -/
theorem transition_inverse (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) :
    transition (transition x) = x := by
  funext i
  fin_cases i <;> simp [transition] <;> field_simp

/-- The gluing is holomorphic on `z ≠ 0`. -/
theorem transition_holomorphic : ContDiffOn ℂ 1 transition {x | x 0 ≠ 0} := by
  refine contDiffOn_pi.2 fun i => ?_
  have h0 : ContDiffOn ℂ 1 (fun x : Fin 3 → ℂ => x 0) {x | x 0 ≠ 0} :=
    (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn
  have h1 : ContDiffOn ℂ 1 (fun x : Fin 3 → ℂ => x 1) {x | x 0 ≠ 0} :=
    (contDiff_apply ℂ ℂ (1 : Fin 3)).contDiffOn
  have h2 : ContDiffOn ℂ 1 (fun x : Fin 3 → ℂ => x 2) {x | x 0 ≠ 0} :=
    (contDiff_apply ℂ ℂ (2 : Fin 3)).contDiffOn
  fin_cases i
  · exact (h0.inv fun x hx => hx).congr fun x _ => by simp [transition]
  · exact (h0.mul h1).congr fun x _ => by simp [transition]
  · exact (h0.mul h2).congr fun x _ => by simp [transition]

theorem transition_zero_ne (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) : transition x 0 ≠ 0 := by
  simp [transition, hx]

/-- The overlap `z ≠ 0` of the two charts. -/
abbrev TwoChartOverlap := {x : Fin 3 → ℂ // x 0 ≠ 0}
/-- The overlap seen in the first chart. -/
def overlapLeft : TwoChartOverlap → (Fin 3 → ℂ) := Subtype.val
/-- The overlap seen in the second chart. -/
def overlapRight : TwoChartOverlap → (Fin 3 → ℂ) := transition ∘ Subtype.val
/-- The two-chart carrier: two copies of `ℂ³` glued along the transition. -/
abbrev TwoChartSpace := Glue overlapLeft overlapRight
/-- The first chart of the two-chart carrier. -/
def chart₀ : (Fin 3 → ℂ) → TwoChartSpace := Glue.inl overlapLeft overlapRight
/-- The second chart of the two-chart carrier. -/
def chart₁ : (Fin 3 → ℂ) → TwoChartSpace := Glue.inr overlapLeft overlapRight

theorem isOpen_overlap : IsOpen {x : Fin 3 → ℂ | x 0 ≠ 0} :=
  isOpen_ne.preimage (continuous_apply 0)

theorem range_overlapLeft : range overlapLeft = {x : Fin 3 → ℂ | x 0 ≠ 0} := by
  ext x; simp [overlapLeft]

theorem range_overlapRight : range overlapRight = {x : Fin 3 → ℂ | x 0 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩; exact transition_zero_ne q.1 q.2
  · intro hx
    exact ⟨⟨transition x, transition_zero_ne x hx⟩, by
      simp [overlapRight, transition_inverse x hx]⟩

theorem overlapLeft_isOpenEmbedding : IsOpenEmbedding overlapLeft :=
  isOpen_overlap.isOpenEmbedding_subtypeVal

theorem overlapRight_isOpenEmbedding : IsOpenEmbedding overlapRight := by
  have hc : Continuous overlapRight :=
    transition_holomorphic.continuousOn.comp_continuous continuous_subtype_val fun q => q.2
  have hi : Injective overlapRight := by
    intro q q' h
    apply Subtype.ext
    have := congrArg transition h
    simpa [overlapRight, transition_inverse _ q.2, transition_inverse _ q'.2] using this
  refine .of_continuous_injective_isOpenMap hc hi ?_
  intro S hS
  -- the image of `S` is its preimage under the involution
  have himg : overlapRight '' S = {x | x 0 ≠ 0} ∩ (fun x => transition x) ⁻¹' (Subtype.val '' S) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨transition_zero_ne q.1 q.2, q, hq, ?_⟩
      simp [overlapRight, transition_inverse _ q.2]
    · rintro ⟨hx, q, hq, hqx⟩
      refine ⟨q, hq, ?_⟩
      simp only [overlapRight, comp_apply, hqx, transition_inverse x hx]
  rw [himg]
  obtain ⟨T, hT, hTS⟩ := isOpen_induced_iff.1 hS
  have : Subtype.val '' S = {x : Fin 3 → ℂ | x 0 ≠ 0} ∩ T := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, by rw [← hTS] at hq; exact hq⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨⟨x, hx⟩, by rw [← hTS]; exact hxT, rfl⟩
  rw [this]
  exact transition_holomorphic.continuousOn.isOpen_inter_preimage isOpen_overlap
    (isOpen_overlap.inter hT)

instance : Nonempty TwoChartOverlap := ⟨⟨fun _ => 1, one_ne_zero⟩⟩

theorem overlapHolomorphic_two :
    ComplexManifold.overlapHolomorphic (E := Fin 3 → ℂ) overlapLeft_isOpenEmbedding
      overlapRight_isOpenEmbedding := by
  rw [ComplexManifold.overlapHolomorphic_iff]
  constructor
  · rw [range_overlapLeft]
    refine transition_holomorphic.contMDiffOn.congr fun x hx => ?_
    have : x = overlapLeft ⟨x, hx⟩ := rfl
    rw [this, Glue.transitionLR_apply]
    rfl
  · rw [range_overlapRight]
    refine transition_holomorphic.contMDiffOn.congr fun x hx => ?_
    have : x = overlapRight ⟨transition x, transition_zero_ne x hx⟩ := by
      simp [overlapRight, transition_inverse x hx]
    rw [this, Glue.transitionRL_apply]
    simp [overlapLeft, overlapRight, transition_inverse x hx]

/-- The complex structure of the two-chart carrier. -/
def twoChartAtlas : Atlas (Fin 3 → ℂ) TwoChartSpace :=
  ⟨ComplexManifold.glueAtlas overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding,
    (ComplexManifold.holomorphic_gluing overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding
      overlapHolomorphic_two).1⟩


/-- **The explicit two-chart manifold.** The gluing is a Hausdorff second-countable complex
threefold covered by its two charts, which are holomorphic open embeddings meeting exactly along
the transition. -/
theorem twoChartManifold : T2Space TwoChartSpace ∧ SecondCountableTopology TwoChartSpace ∧
    IsOpenEmbedding chart₀ ∧ IsOpenEmbedding chart₁ ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) twoChartAtlas.charts chart₀ ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) twoChartAtlas.charts chart₁ ∧
    range chart₀ ∪ range chart₁ = univ ∧
    ∀ x y, chart₀ x = chart₁ y ↔ x 0 ≠ 0 ∧ y = transition x := by
  refine ⟨?_, Glue.secondCountableTopology overlapLeft_isOpenEmbedding
      overlapRight_isOpenEmbedding,
    Glue.isOpenEmbedding_inl overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding,
    Glue.isOpenEmbedding_inr overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding,
    (by let _ := twoChartAtlas.charts
        exact (ComplexManifold.holomorphic_gluing overlapLeft_isOpenEmbedding
          overlapRight_isOpenEmbedding overlapHolomorphic_two).2.1.contMDiff),
    (by let _ := twoChartAtlas.charts
        exact (ComplexManifold.holomorphic_gluing overlapLeft_isOpenEmbedding
          overlapRight_isOpenEmbedding overlapHolomorphic_two).2.2.contMDiff), ?_, ?_⟩
  · rw [ComplexManifold.glue_t2_iff_graph_closed overlapLeft_isOpenEmbedding
      overlapRight_isOpenEmbedding]
    have : range (fun a : TwoChartOverlap => (overlapLeft a, overlapRight a)) =
        {p : (Fin 3 → ℂ) × (Fin 3 → ℂ) | p.1 0 * p.2 0 = 1 ∧ p.2 1 = p.1 0 * p.1 1 ∧
          p.2 2 = p.1 0 * p.1 2} := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨q, hq⟩
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        simp [overlapLeft, overlapRight, transition, q.2]
      · rintro ⟨h0, h1, h2⟩
        have hx : x 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
        refine ⟨⟨x, hx⟩, ?_⟩
        simp only [overlapLeft, overlapRight, comp_apply, Prod.mk.injEq, true_and]
        funext i
        fin_cases i
        · simp [transition]; exact (eq_inv_of_mul_eq_one_right h0).symm
        · simp only at h1; simp [transition, h1]
        · simp only at h2; simp [transition, h2]
    rw [this]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)) <;> fun_prop
  · ext z
    simp only [mem_union, mem_range, mem_univ, iff_true]
    rcases Glue.exists_rep z with ⟨x, hx⟩ | ⟨y, -, hy⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨y, hy⟩
  · intro x y
    rw [chart₀, chart₁, ComplexManifold.glue_inl_eq_inr_iff overlapLeft_isOpenEmbedding.injective
      overlapRight_isOpenEmbedding.injective]
    constructor
    · rintro ⟨q, rfl, rfl⟩; exact ⟨q.2, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl, rfl⟩

section CharacterCharts

/-- The full-dimensional smooth cone of an ordered lattice basis. -/
def fullCone (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) : SmoothCone 3 := ⟨e,3,le_rfl⟩

/-- The coordinate domain of a full-dimensional cone is all of `ℂ³`. -/
def fullChartHomeo (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) :
    (Fin 3 → ℂ) ≃ₜ (fullCone e).smoothChartOpen where
  toFun x := ⟨x, fun i hi => absurd hi (by simp [fullCone])⟩
  invFun z := z.val
  left_inv x := rfl
  right_inv z := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

theorem fullChartHomeo_bihol (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) :
    Bihol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ))
      (inferInstance : ChartedSpace (Fin 3 → ℂ) (fullCone e).smoothChartOpen)
      (fullChartHomeo e) := by
  constructor
  · show ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fullChartHomeo e)
    rw [ComplexManifold.holomorphic_into_open_iff]
    exact contMDiff_id
  · exact contMDiff_subtype_val

/-- Two smooth cones with the same real cone have canonically homeomorphic character spaces. -/
def sameConeHomeo (σ τ : SmoothCone 3) (h : σ.realCone = τ.realCone) :
    σ.characterPoint ≃ₜ τ.characterPoint where
  toFun := σ.faceEmbedding τ ((SmoothCone.IsFace.congr_left h.symm).1 (SmoothCone.IsFace.refl τ))
  invFun := τ.faceEmbedding σ ((SmoothCone.IsFace.congr_left h).1 (SmoothCone.IsFace.refl σ))
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := MonoidHom.ext fun _ => rfl
  continuous_toFun := σ.faceEmbedding_continuous τ _
  continuous_invFun := τ.faceEmbedding_continuous σ _

theorem sameConeHomeo_bihol (σ τ : SmoothCone 3) (h : σ.realCone = τ.realCone) :
    Bihol σ.atlas.charts τ.atlas.charts (sameConeHomeo σ τ h) :=
  ⟨σ.faceEmbedding_Hol τ ((SmoothCone.IsFace.congr_left h.symm).1 (SmoothCone.IsFace.refl τ)),
    τ.faceEmbedding_Hol σ ((SmoothCone.IsFace.congr_left h).1 (SmoothCone.IsFace.refl σ))⟩

/-- **The first character chart**: `ℂ³` with coordinates `(z, a, b)` dual to the ray basis of the
first cone; a point is the character `m ↦ ∏ xᵢ ^ ⟨m, eᵢ⟩`. -/
def firstCharacterChart (σ : SmoothCone 3) (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ))
    (hσ : σ.realCone = (fullCone e).realCone) : (Fin 3 → ℂ) ≃ₜ σ.characterPoint :=
  (fullChartHomeo e).trans ((fullCone e).coordinateHomeomorph.symm.trans
    (sameConeHomeo (fullCone e) σ hσ.symm))

/-- The first character chart is biholomorphic and given by the displayed monomials. -/
theorem firstCharacterChart_spec (σ : SmoothCone 3) (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ))
    (hσ : σ.realCone = (fullCone e).realCone) :
    Bihol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) σ.atlas.charts
      (firstCharacterChart σ e hσ) ∧
    ∀ x (m : σ.characterMonoid), firstCharacterChart σ e hσ x (Multiplicative.ofAdd m) =
      ∏ i, x i ^ dotProduct m.val (e i) := by
  refine ⟨?_, fun x m => rfl⟩
  exact Bihol.trans _ _ _ (fullChartHomeo_bihol e)
    (Bihol.trans _ _ _ (Bihol.symm _ _ (fullCone e).coordinateHomeomorph_biholomorphic)
      (sameConeHomeo_bihol _ _ _))

/-- The coordinate permutation `(w, c, d) ↦ (c, d, w)`. -/
def secondPermutation : (Fin 3 → ℂ) ≃ₜ (Fin 3 → ℂ) :=
  (permCLE (finRotate 3)).toHomeomorph

theorem secondPermutation_apply (x : Fin 3 → ℂ) :
    secondPermutation x = ![x 1, x 2, x 0] := by
  funext i; fin_cases i <;> rfl

theorem secondPermutation_bihol :
    Bihol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ))
      (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) secondPermutation :=
  ⟨(permCLE (finRotate 3)).contDiff.contMDiff, (permCLE (finRotate 3)).symm.contDiff.contMDiff⟩

/-- **The second character chart**: `ℂ³` with coordinates `(w, c, d)`, where `(c, d, w)` are dual
to the ray basis `(e₁, e₂, e₁ + e₂ - e₀)` of the second cone. -/
def secondCharacterChart (σ : SmoothCone 3) (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ))
    (hσ : σ.realCone = (fullCone (secondRayBasis e)).realCone) :
    (Fin 3 → ℂ) ≃ₜ σ.characterPoint :=
  secondPermutation.trans ((fullChartHomeo (secondRayBasis e)).trans
    ((fullCone (secondRayBasis e)).coordinateHomeomorph.symm.trans
      (sameConeHomeo (fullCone (secondRayBasis e)) σ hσ.symm)))

/-- The second character chart is biholomorphic and given by the displayed monomials. -/
theorem secondCharacterChart_spec (σ : SmoothCone 3) (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ))
    (hσ : σ.realCone = (fullCone (secondRayBasis e)).realCone) :
    Bihol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) σ.atlas.charts
      (secondCharacterChart σ e hσ) ∧
    ∀ x (m : σ.characterMonoid), secondCharacterChart σ e hσ x (Multiplicative.ofAdd m) =
      x 1 ^ dotProduct m.val (e 1) * x 2 ^ dotProduct m.val (e 2) *
        x 0 ^ dotProduct m.val (e 1 + e 2 - e 0) := by
  refine ⟨?_, fun x m => ?_⟩
  · exact Bihol.trans _ _ _ secondPermutation_bihol (Bihol.trans _ _ _ (fullChartHomeo_bihol _)
      (Bihol.trans _ _ _
        (Bihol.symm _ _ (fullCone (secondRayBasis e)).coordinateHomeomorph_biholomorphic)
        (sameConeHomeo_bihol _ _ _)))
  · obtain ⟨h0, h1, h2, -⟩ := secondRayBasis_values e
    show ∏ i, (secondPermutation x) i ^ dotProduct m.val (secondRayBasis e i) = _
    rw [Fin.prod_univ_three, h0, h1, h2, secondPermutation_apply]
    rfl

end CharacterCharts

section TwoCone

/-- Pairing with an integral vector, as a real linear functional. -/
def dotL (a : Fin 3 → ℤ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct (fun j => (a j : ℝ)) v
  map_add' v w := dotProduct_add _ v w
  map_smul' c v := dotProduct_smul c _ v

theorem dotL_cast (a b : Fin 3 → ℤ) :
    dotL a (fun j => (b j : ℝ)) = ((dotProduct a b : ℤ) : ℝ) := by
  simp [dotL, dotProduct]

/-- Points of the real cone of a full-dimensional cone are the nonnegative combinations of its
rays. -/
theorem mem_fullCone_realCone (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (v : Fin 3 → ℝ) :
    v ∈ (fullCone B).realCone ↔
      ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ v = ∑ i, t i • (fun j => (B i j : ℝ)) := by
  constructor
  · rintro ⟨t, ht, -, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, fun i hi => absurd hi (by simp [fullCone]), rfl⟩

/-- The dual character of index `k` of a full-dimensional cone. -/
def dualCharacter (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (k : Fin 3) : Fin 3 → ℤ :=
  ((fullCone B).characterCoordinate k).val

theorem dualCharacter_pair (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (k i : Fin 3) :
    dotProduct (dualCharacter B k) (B i) = if i = k then 1 else 0 :=
  (fullCone B).dual_basis_pair k i

theorem dualCharacter_mem (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (k : Fin 3) :
    dualCharacter B k ∈ (fullCone B).characterMonoid :=
  ((fullCone B).characterCoordinate k).property

/-- A cone spanned by all rays but one of a full-dimensional cone is a face of it. -/
theorem isFace_of_coordinate (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (k : Fin 3)
    (τ : SmoothCone 3)
    (hτ : ∀ v, v ∈ τ.realCone ↔ ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ t k = 0 ∧
      v = ∑ i, t i • (fun j => (B i j : ℝ))) :
    τ.IsFace (fullCone B) := by
  have hl : ∀ t : Fin 3 → ℝ, dotL (dualCharacter B k) (∑ i, t i • (fun j => (B i j : ℝ))) = t k := by
    intro t
    simp only [map_sum, map_smul, dotL_cast, dualCharacter_pair, smul_eq_mul]
    simp
  refine ⟨dotL (dualCharacter B k), ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := (mem_fullCone_realCone B v).1 hv
    rw [hl]; exact ht k
  · ext v
    simp only [mem_setOf_eq]
    rw [hτ, mem_fullCone_realCone]
    constructor
    · rintro ⟨t, ht, htk, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by rw [hl]; exact htk⟩
    · rintro ⟨⟨t, ht, rfl⟩, h0⟩
      rw [hl] at h0
      exact ⟨t, ht, h0, rfl⟩

/-- The edge cone spanned by `e₁, e₂`. -/
def edgeCone (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) : SmoothCone 3 :=
  ⟨e.reindex (finRotate 3).symm, 2, by norm_num⟩

theorem mem_edgeCone_realCone (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (v : Fin 3 → ℝ) :
    v ∈ (edgeCone e).realCone ↔ ∃ s₀ s₁ : ℝ, 0 ≤ s₀ ∧ 0 ≤ s₁ ∧
      v = s₀ • (fun j => (e 1 j : ℝ)) + s₁ • (fun j => (e 2 j : ℝ)) := by
  have hb : ∀ i, (edgeCone e).basis i = e (finRotate 3 i) := fun i => by
    simp [edgeCone, Module.Basis.reindex_apply]
  have hdim : (edgeCone e).dimension = 2 := rfl
  constructor
  · rintro ⟨s, hs, hs2, rfl⟩
    refine ⟨s 0, s 1, hs 0, hs 1, ?_⟩
    rw [Fin.sum_univ_three, hs2 2 (by rw [hdim]; rfl), zero_smul, add_zero, hb, hb]
    rfl
  · rintro ⟨s₀, s₁, h₀, h₁, rfl⟩
    refine ⟨![s₀, s₁, 0], fun i => by fin_cases i <;> simp [h₀, h₁], fun i hi => ?_, ?_⟩
    · rw [hdim] at hi
      fin_cases i <;> simp_all
    · rw [Fin.sum_univ_three, hb, hb]
      simp

theorem edgeCone_isFace_first (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) :
    (edgeCone e).IsFace (fullCone e) := by
  refine isFace_of_coordinate e 0 _ fun v => ?_
  rw [mem_edgeCone_realCone]
  constructor
  · rintro ⟨s₀, s₁, h₀, h₁, rfl⟩
    refine ⟨![0, s₀, s₁], fun i => by fin_cases i <;> simp [h₀, h₁], rfl, ?_⟩
    rw [Fin.sum_univ_three]; simp
  · rintro ⟨t, ht, ht0, rfl⟩
    refine ⟨t 1, t 2, ht 1, ht 2, ?_⟩
    rw [Fin.sum_univ_three, ht0, zero_smul, zero_add]

theorem edgeCone_isFace_second (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) :
    (edgeCone e).IsFace (fullCone (secondRayBasis e)) := by
  obtain ⟨h0, h1, -, -⟩ := secondRayBasis_values e
  refine isFace_of_coordinate (secondRayBasis e) 2 _ fun v => ?_
  rw [mem_edgeCone_realCone]
  constructor
  · rintro ⟨s₀, s₁, h₀, h₁, rfl⟩
    refine ⟨![s₀, s₁, 0], fun i => by fin_cases i <;> simp [h₀, h₁], rfl, ?_⟩
    rw [Fin.sum_univ_three, h0, h1]; simp
  · rintro ⟨t, ht, ht2, rfl⟩
    refine ⟨t 0, t 1, ht 0, ht 1, ?_⟩
    rw [Fin.sum_univ_three, ht2, zero_smul, add_zero, h0, h1]

/-- Two adjacent unimodular cones `⟨e₀, e₁, e₂⟩`, `⟨e₁, e₂, e₁ + e₂ - e₀⟩` of a smooth fan. -/
structure TwoConeData {ι : Type u} (fan : SmoothFan 3 ι) where
  basis : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)
  plus : ι
  minus : ι
  plus_cone : (fan.cone plus).realCone = (fullCone basis).realCone
  minus_cone : (fan.cone minus).realCone = (fullCone (secondRayBasis basis)).realCone

theorem mem_characterMonoid_of_realCone {σ τ : SmoothCone 3} (h : σ.realCone = τ.realCone)
    {m : Fin 3 → ℤ} (hm : m ∈ τ.characterMonoid) : m ∈ σ.characterMonoid :=
  σ.characterMonoid_antitone τ ((SmoothCone.IsFace.congr_left h.symm).1 (SmoothCone.IsFace.refl τ))
    hm

/-- **The exact common-face equality.** The two character charts meet in the toric space exactly
along the gluing `(z, a, b) ↦ (z⁻¹, z a, z b)` on `z ≠ 0`. -/
theorem commonFaceEquality {ι : Type u} (fan : SmoothFan 3 ι) (d : TwoConeData fan)
    (x y : Fin 3 → ℂ) :
    toricChartMap fan d.plus (firstCharacterChart _ d.basis d.plus_cone x) =
      toricChartMap fan d.minus (secondCharacterChart _ d.basis d.minus_cone y) ↔
      x 0 ≠ 0 ∧ y = transition x := by
  classical
  obtain ⟨hf0, hf1, hf2, -⟩ := secondRayBasis_values d.basis
  obtain ⟨hd0, hd1, hd2⟩ := secondDualBasis d.basis
  set e := d.basis
  set P := fan.cone d.plus
  set M := fan.cone d.minus
  set f := secondRayBasis e
  -- characters of the two cones
  have hP : ∀ k, dualCharacter e k ∈ P.characterMonoid := fun k =>
    mem_characterMonoid_of_realCone d.plus_cone (dualCharacter_mem e k)
  have hM : ∀ k, dualCharacter f k ∈ M.characterMonoid := fun k =>
    mem_characterMonoid_of_realCone d.minus_cone (dualCharacter_mem f k)
  have hdc : ∀ (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) k j,
      dualCharacter B k j = B.coord k (Pi.single j 1) := fun _ _ _ => rfl
  have hb0 : dualCharacter f 0 = dualCharacter e 0 + dualCharacter e 1 := by
    funext j; simp only [hdc, Pi.add_apply, hd0, LinearMap.add_apply]
  have hb1 : dualCharacter f 1 = dualCharacter e 0 + dualCharacter e 2 := by
    funext j; simp only [hdc, Pi.add_apply, hd1, LinearMap.add_apply]
  have hb2 : dualCharacter f 2 = -dualCharacter e 0 := by
    funext j; simp only [hdc, Pi.neg_apply, hd2, LinearMap.neg_apply]
  -- values of the two charts on these characters
  have hpx : ∀ k, firstCharacterChart P e d.plus_cone x
      (Multiplicative.ofAdd ⟨dualCharacter e k, hP k⟩) = x k := by
    intro k
    rw [(firstCharacterChart_spec P e d.plus_cone).2]
    simp only [dualCharacter_pair, Fin.prod_univ_three]
    fin_cases k <;> simp
  have hqy : ∀ k, secondCharacterChart M e d.minus_cone y
      (Multiplicative.ofAdd ⟨dualCharacter f k, hM k⟩) = ![y 1, y 2, y 0] k := by
    intro k
    rw [(secondCharacterChart_spec M e d.minus_cone).2]
    have e1 : e 1 = f 0 := hf0.symm
    have e2 : e 2 = f 1 := hf1.symm
    have e3 : e 1 + e 2 - e 0 = f 2 := hf2.symm
    rw [e3, e1, e2]
    simp only [dualCharacter_pair]
    fin_cases k <;> simp
  constructor
  · intro h
    obtain ⟨K, hKP, hKM, q, hqP, hqM⟩ := Quotient.exact h
    -- the values of `q`
    have hqa : ∀ k, q (Multiplicative.ofAdd ⟨dualCharacter e k,
        (fan.cone K).characterMonoid_antitone P hKP (hP k)⟩) = x k := by
      intro k
      calc _ = (fan.cone K).faceEmbedding P hKP q
            (Multiplicative.ofAdd ⟨dualCharacter e k, hP k⟩) := rfl
        _ = x k := by rw [hqP]; exact hpx k
    have hqb : ∀ k, q (Multiplicative.ofAdd ⟨dualCharacter f k,
        (fan.cone K).characterMonoid_antitone M hKM (hM k)⟩) = ![y 1, y 2, y 0] k := by
      intro k
      calc _ = (fan.cone K).faceEmbedding M hKM q
            (Multiplicative.ofAdd ⟨dualCharacter f k, hM k⟩) := rfl
        _ = _ := by rw [hqM]; exact hqy k
    have key : ∀ (a b : Fin 3 → ℤ) (ha : a ∈ (fan.cone K).characterMonoid)
        (hb : b ∈ (fan.cone K).characterMonoid), a = b →
        q (Multiplicative.ofAdd ⟨a, ha⟩) = q (Multiplicative.ofAdd ⟨b, hb⟩) := by
      intro a b ha hb h; subst h; rfl
    have hmul : ∀ (a b : Fin 3 → ℤ) (ha : a ∈ (fan.cone K).characterMonoid)
        (hb : b ∈ (fan.cone K).characterMonoid),
        q (Multiplicative.ofAdd ⟨a + b, add_mem ha hb⟩) =
          q (Multiplicative.ofAdd ⟨a, ha⟩) * q (Multiplicative.ofAdd ⟨b, hb⟩) := by
      intro a b ha hb
      rw [← map_mul]; rfl
    have hneg : dualCharacter e 0 + dualCharacter f 2 = 0 := by rw [hb2]; abel
    have h0 : x 0 * y 0 = 1 := by
      have ha := (fan.cone K).characterMonoid_antitone P hKP (hP 0)
      have hb := (fan.cone K).characterMonoid_antitone M hKM (hM 2)
      have := hmul (dualCharacter e 0) (dualCharacter f 2) ha hb
      rw [hqa 0, hqb 2] at this
      have h1 : q (Multiplicative.ofAdd ⟨dualCharacter e 0 + dualCharacter f 2, add_mem ha hb⟩)
          = 1 := by
        rw [key _ 0 _ (zero_mem _) hneg]
        exact map_one q
      rw [h1] at this
      exact this.symm
    have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
    refine ⟨hx0, ?_⟩
    have h1 : y 1 = x 0 * x 1 := by
      have := hmul (dualCharacter e 0) (dualCharacter e 1)
        ((fan.cone K).characterMonoid_antitone P hKP (hP 0))
        ((fan.cone K).characterMonoid_antitone P hKP (hP 1))
      rw [hqa 0, hqa 1] at this
      rw [← this]
      have h' : _ = y 1 := hqb 0
      rw [← h']
      exact key _ _ _ _ hb0
    have h2 : y 2 = x 0 * x 2 := by
      have := hmul (dualCharacter e 0) (dualCharacter e 2)
        ((fan.cone K).characterMonoid_antitone P hKP (hP 0))
        ((fan.cone K).characterMonoid_antitone P hKP (hP 2))
      rw [hqa 0, hqa 2] at this
      rw [← this]
      have h' : _ = y 2 := hqb 1
      rw [← h']
      exact key _ _ _ _ hb1
    funext k
    fin_cases k
    · simp [transition]; exact eq_inv_of_mul_eq_one_right h0
    · simp [transition, h1]
    · simp [transition, h2]
  · rintro ⟨hx0, rfl⟩
    -- the common edge cone of the fan
    have hEP : (edgeCone e).IsFace P :=
      (SmoothCone.IsFace.congr_right d.plus_cone).2 (edgeCone_isFace_first e)
    have hEM : (edgeCone e).IsFace M :=
      (SmoothCone.IsFace.congr_right d.minus_cone).2 (edgeCone_isFace_second e)
    obtain ⟨j, hj⟩ := fan.faces d.plus (edgeCone e) hEP
    have hjP : (fan.cone j).IsFace P := (SmoothCone.IsFace.congr_left hj).2 hEP
    have hjM : (fan.cone j).IsFace M := (SmoothCone.IsFace.congr_left hj).2 hEM
    have hK : ∀ m ∈ (fan.cone j).characterMonoid, 0 ≤ dotProduct m (e 1) ∧ 0 ≤ dotProduct m (e 2) := by
      intro m hm
      have hm' := mem_characterMonoid_of_realCone hj.symm hm
      have hb : ∀ i, (edgeCone e).basis i = e (finRotate 3 i) := fun i => by
        simp [edgeCone, Module.Basis.reindex_apply]
      have h0 := hm' 0 (by show 0 < 2; norm_num)
      have h1 := hm' 1 (by show 1 < 2; norm_num)
      rw [hb] at h0 h1
      exact ⟨h0, h1⟩
    -- the character point of the edge chart
    let q : (fan.cone j).characterPoint :=
      { toFun := fun m => x 0 ^ dotProduct m.toAdd.val (e 0) * x 1 ^ dotProduct m.toAdd.val (e 1) *
          x 2 ^ dotProduct m.toAdd.val (e 2)
        map_one' := by simp
        map_mul' := by
          intro m m'
          obtain ⟨hm1, hm2⟩ := hK _ m.toAdd.property
          obtain ⟨hm1', hm2'⟩ := hK _ m'.toAdd.property
          change x 0 ^ dotProduct (m.toAdd.val + m'.toAdd.val) (e 0) *
              x 1 ^ dotProduct (m.toAdd.val + m'.toAdd.val) (e 1) *
              x 2 ^ dotProduct (m.toAdd.val + m'.toAdd.val) (e 2) = _
          simp only [add_dotProduct]
          have hz : ∀ (z : ℂ) (a b : ℤ), 0 ≤ a → 0 ≤ b → z ^ (a + b) = z ^ a * z ^ b := by
            intro z a b ha hb
            apply zpow_add'
            by_cases hab : a + b = 0
            · right; right; constructor <;> omega
            · right; left; exact hab
          rw [zpow_add₀ hx0, hz _ _ _ hm1 hm1', hz _ _ _ hm2 hm2']
          ring }
    have hq : ∀ m : (fan.cone j).characterMonoid, q (Multiplicative.ofAdd m) =
        x 0 ^ dotProduct m.val (e 0) * x 1 ^ dotProduct m.val (e 1) *
          x 2 ^ dotProduct m.val (e 2) := fun m => rfl
    apply Quotient.sound
    refine ⟨j, hjP, hjM, q, ?_, ?_⟩
    · apply MonoidHom.ext
      intro m
      show q (Multiplicative.ofAdd ⟨m.toAdd.val, _⟩) = _
      rw [hq]
      show _ = firstCharacterChart P e d.plus_cone x (Multiplicative.ofAdd m.toAdd)
      rw [(firstCharacterChart_spec P e d.plus_cone).2, Fin.prod_univ_three]
    · apply MonoidHom.ext
      intro m
      show q (Multiplicative.ofAdd ⟨m.toAdd.val, _⟩) = _
      rw [hq]
      show _ = secondCharacterChart M e d.minus_cone (transition x) (Multiplicative.ofAdd m.toAdd)
      rw [(secondCharacterChart_spec M e d.minus_cone).2]
      obtain ⟨hm1, hm2⟩ := hK _ ((fan.cone j).characterMonoid_antitone M hjM m.toAdd.property)
      simp only [transition, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, dotProduct_sub, dotProduct_add]
      set α := dotProduct m.toAdd.val (e 1)
      set β := dotProduct m.toAdd.val (e 2)
      set γ := dotProduct m.toAdd.val (e 0)
      rw [mul_zpow, mul_zpow, inv_zpow', zpow_neg, zpow_sub₀ hx0, zpow_add₀ hx0]
      have h1 : x 0 ^ α ≠ 0 := zpow_ne_zero _ hx0
      have h2 : x 0 ^ β ≠ 0 := zpow_ne_zero _ hx0
      have h3 : x 0 ^ γ ≠ 0 := zpow_ne_zero _ hx0
      field_simp

end TwoCone

section Subfan

variable {ι : Type u} (fan : SmoothFan 3 ι) (d : TwoConeData fan)

/-- The indices of the faces of the two cones. -/
def twoConeIndices {ι : Type u} (fan : SmoothFan 3 ι) (d : TwoConeData fan) : Set ι :=
  {i | (fan.cone i).IsFace (fan.cone d.plus) ∨ (fan.cone i).IsFace (fan.cone d.minus)}

/-- The faces of the two cones form a subfan. -/
theorem twoConeIndices_subfan {ι : Type u} (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    IsSubfan fan (twoConeIndices fan d) := by
  rintro i (hi | hi) j hj
  · exact Or.inl (hj.trans hi)
  · exact Or.inr (hj.trans hi)

/-- The two-cone subfan. -/
abbrev twoConeFan : SmoothFan 3 (twoConeIndices fan d) :=
  restrictFan fan (twoConeIndices fan d) (twoConeIndices_subfan fan d)

/-- The first cone as an index of the subfan. -/
def plusIndex : twoConeIndices fan d := ⟨d.plus, Or.inl (SmoothCone.IsFace.refl _)⟩
/-- The second cone as an index of the subfan. -/
def minusIndex : twoConeIndices fan d := ⟨d.minus, Or.inr (SmoothCone.IsFace.refl _)⟩

/-- The two cones as data of the subfan. -/
def twoConeSubfanData : TwoConeData (twoConeFan fan d) :=
  ⟨d.basis, plusIndex fan d, minusIndex fan d, d.plus_cone, d.minus_cone⟩

/-- A biholomorphic homeomorphism as a diffeomorphism. -/
def biholDiffeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace (Fin 3 → ℂ) X) (cY : ChartedSpace (Fin 3 → ℂ) Y) (φ : X ≃ₜ Y)
    (h : Bihol cX cY φ) :
    letI := cX; letI := cY; Diffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) X Y 1 :=
  letI := cX; letI := cY
  { toEquiv := φ.toEquiv
    contMDiff_toFun := h.1
    contMDiff_invFun := h.2 }

/-- The first chart of the subfan space. -/
def plusMap : (Fin 3 → ℂ) → ToricFanSpace (twoConeFan fan d) := fun x =>
  toricChartMap (twoConeFan fan d) (plusIndex fan d)
    (firstCharacterChart (fan.cone d.plus) d.basis d.plus_cone x)

/-- The second chart of the subfan space. -/
def minusMap : (Fin 3 → ℂ) → ToricFanSpace (twoConeFan fan d) := fun y =>
  toricChartMap (twoConeFan fan d) (minusIndex fan d)
    (secondCharacterChart (fan.cone d.minus) d.basis d.minus_cone y)

theorem plus_minus_iff (x y : Fin 3 → ℂ) :
    plusMap fan d x = minusMap fan d y ↔ x 0 ≠ 0 ∧ y = transition x :=
  commonFaceEquality (twoConeFan fan d) (twoConeSubfanData fan d) x y

theorem plusMap_overlap (a : TwoChartOverlap) :
    plusMap fan d (overlapLeft a) = minusMap fan d (overlapRight a) :=
  (plus_minus_iff fan d _ _).2 ⟨a.2, rfl⟩

theorem plusMap_localDiffeomorph :
    letI := (toricFanAtlas (twoConeFan fan d)).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (plusMap fan d) := by
  letI := (toricFanAtlas (twoConeFan fan d)).charts
  letI := ((twoConeFan fan d).cone (plusIndex fan d)).atlas.charts
  letI := (fan.cone d.plus).atlas.charts
  intro x
  have h1 := (biholDiffeomorph _ _ _
    (firstCharacterChart_spec (fan.cone d.plus) d.basis d.plus_cone).1).isLocalDiffeomorph x
  have h2 := toricChartMap_localDiffeomorph (twoConeFan fan d) (plusIndex fan d)
    (firstCharacterChart (fan.cone d.plus) d.basis d.plus_cone x)
  exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, Fin 3 → ℂ))
    (P := ToricFanSpace (twoConeFan fan d)) h1 h2

theorem minusMap_localDiffeomorph :
    letI := (toricFanAtlas (twoConeFan fan d)).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (minusMap fan d) := by
  letI := (toricFanAtlas (twoConeFan fan d)).charts
  letI := ((twoConeFan fan d).cone (minusIndex fan d)).atlas.charts
  letI := (fan.cone d.minus).atlas.charts
  intro x
  have h1 := (biholDiffeomorph _ _ _
    (secondCharacterChart_spec (fan.cone d.minus) d.basis d.minus_cone).1).isLocalDiffeomorph x
  have h2 := toricChartMap_localDiffeomorph (twoConeFan fan d) (minusIndex fan d)
    (secondCharacterChart (fan.cone d.minus) d.basis d.minus_cone x)
  exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, Fin 3 → ℂ))
    (P := ToricFanSpace (twoConeFan fan d)) h1 h2

theorem plusMap_injective : Injective (plusMap fan d) := fun _ _ h =>
  (firstCharacterChart _ _ _).injective (toricChartMap_injective _ _ h)

theorem minusMap_injective : Injective (minusMap fan d) := fun _ _ h =>
  (secondCharacterChart _ _ _).injective (toricChartMap_injective _ _ h)

theorem plus_minus_cover : range (plusMap fan d) ∪ range (minusMap fan d) = univ := by
  ext z
  simp only [mem_union, mem_range, mem_univ, iff_true]
  obtain ⟨i, p, rfl⟩ := toricChartMap_surjective (twoConeFan fan d) z
  rcases i.2 with hi | hi
  · left
    refine ⟨(firstCharacterChart (fan.cone d.plus) d.basis d.plus_cone).symm
      ((fan.cone i).faceEmbedding (fan.cone d.plus) hi p), ?_⟩
    simp only [plusMap, Homeomorph.apply_symm_apply]
    have := toricChartMap_overlap (twoConeFan fan d) i (plusIndex fan d) i
      (SmoothCone.IsFace.refl _) hi p
    rw [SmoothCone.faceEmbedding_refl] at this
    exact this.symm
  · right
    refine ⟨(secondCharacterChart (fan.cone d.minus) d.basis d.minus_cone).symm
      ((fan.cone i).faceEmbedding (fan.cone d.minus) hi p), ?_⟩
    simp only [minusMap, Homeomorph.apply_symm_apply]
    have := toricChartMap_overlap (twoConeFan fan d) i (minusIndex fan d) i
      (SmoothCone.IsFace.refl _) hi p
    rw [SmoothCone.faceEmbedding_refl] at this
    exact this.symm

theorem plus_minus_meet (x y : Fin 3 → ℂ) (h : plusMap fan d x = minusMap fan d y) :
    ∃ a, x = overlapLeft a ∧ y = overlapRight a := by
  obtain ⟨hx, rfl⟩ := (plus_minus_iff fan d x y).1 h
  exact ⟨⟨x, hx⟩, rfl, rfl⟩

/-- The two-chart carrier is biholomorphic to the toric space of the two-cone subfan, by the glued
character charts. -/
def twoConeDiffeomorph :
    letI := twoChartAtlas.charts
    letI := (toricFanAtlas (twoConeFan fan d)).charts
    {D : Diffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) TwoChartSpace
      (ToricFanSpace (twoConeFan fan d)) 1 //
      (D : TwoChartSpace → ToricFanSpace (twoConeFan fan d)) =
        Glue.lift (plusMap fan d) (minusMap fan d) (plusMap_overlap fan d)} :=
  letI := (toricFanAtlas (twoConeFan fan d)).charts
  haveI := (toricFanAtlas (twoConeFan fan d)).manifold
  ComplexManifold.glueDiffeomorph overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding
    overlapHolomorphic_two (plusMap fan d) (minusMap fan d) (plusMap_overlap fan d)
    (plusMap_localDiffeomorph fan d) (minusMap_localDiffeomorph fan d) (plusMap_injective fan d)
    (minusMap_injective fan d) (plus_minus_cover fan d) (plus_minus_meet fan d)

/-- **The two-cone subfan isomorphism**: the homeomorphism of the two-chart carrier onto the toric
space of the two-cone subfan. -/
def twoConeSubfanHomeomorph {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    TwoChartSpace ≃ₜ ToricFanSpace (restrictFan fan (twoConeIndices fan d) (twoConeIndices_subfan fan d)) :=
  letI := twoChartAtlas.charts
  letI := (toricFanAtlas (twoConeFan fan d)).charts
  (twoConeDiffeomorph fan d).1.toHomeomorph

theorem twoConeSubfanHomeomorph_apply {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι)
    (d : TwoConeData fan) (z : TwoChartSpace) :
    twoConeSubfanHomeomorph fan d z =
      Glue.lift (plusMap fan d) (minusMap fan d) (plusMap_overlap fan d) z :=
  congrFun (twoConeDiffeomorph fan d).2 z

/-- The two-cone subfan isomorphism is biholomorphic. -/
theorem twoConeSubfan_biholomorphic {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι)
    (d : TwoConeData fan) :
    Bihol twoChartAtlas.charts
      (toricFanAtlas (restrictFan fan (twoConeIndices fan d) (twoConeIndices_subfan fan d))).charts
      (twoConeSubfanHomeomorph fan d) := by
  letI := twoChartAtlas.charts
  letI := (toricFanAtlas (twoConeFan fan d)).charts
  exact ⟨(twoConeDiffeomorph fan d).1.contMDiff, (twoConeDiffeomorph fan d).1.symm.contMDiff⟩

/-- The selected ambient open embedding of the two-chart carrier. -/
def ambientTwoConeMap {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    TwoChartSpace → ToricFanSpace fan :=
  subfanEmbedding fan (twoConeIndices fan d) (twoConeIndices_subfan fan d) ∘ twoConeSubfanHomeomorph fan d

/-- **The selected ambient open embedding** is a holomorphic open embedding given on the two
charts by the two character charts. -/
theorem ambientTwoConeMap_spec {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    IsOpenEmbedding (ambientTwoConeMap fan d) ∧
    Hol twoChartAtlas.charts (toricFanAtlas fan).charts (ambientTwoConeMap fan d) ∧
    (∀ x, ambientTwoConeMap fan d (chart₀ x) =
      toricChartMap fan d.plus (firstCharacterChart _ d.basis d.plus_cone x)) ∧
    ∀ x, ambientTwoConeMap fan d (chart₁ x) =
      toricChartMap fan d.minus (secondCharacterChart _ d.basis d.minus_cone x) := by
  obtain ⟨hemb, hhol⟩ := subfanEmbedding_open fan (twoConeIndices fan d) (twoConeIndices_subfan fan d)
  refine ⟨hemb.comp (twoConeSubfanHomeomorph fan d).isOpenEmbedding,
    hol_comp _ _ _ (twoConeSubfan_biholomorphic fan d).1 hhol, fun x => ?_, fun x => ?_⟩
  · simp only [ambientTwoConeMap, comp_apply, twoConeSubfanHomeomorph_apply, chart₀,
      Glue.lift_inl, plusMap]
    rfl
  · simp only [ambientTwoConeMap, comp_apply, twoConeSubfanHomeomorph_apply, chart₁,
      Glue.lift_inr, minusMap]
    rfl

end Subfan

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

section ChartTools

variable {X : Type u} [TopologicalSpace X] {E : Type v} [TopologicalSpace E]

/-- The chart inverse to a parametrization `f : E → X` of an open set `S`. -/
def parametrizationChart (f : E → X) (g : X → E) (S : Set X) (hS : IsOpen S)
    (hfS : ∀ x, f x ∈ S) (hgf : ∀ x, g (f x) = x) (hfg : ∀ p ∈ S, f (g p) = p)
    (hf : Continuous f) (hg : ContinuousOn g S) : OpenPartialHomeomorph X E where
  toFun := g
  invFun := f
  source := S
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := hfS x
  left_inv' p hp := hfg p hp
  right_inv' x _ := hgf x
  open_source := hS
  open_target := isOpen_univ
  continuousOn_toFun := hg
  continuousOn_invFun := hf.continuousOn

theorem parametrization_isOpenEmbedding (f : E → X) (g : X → E) (S : Set X) (hS : IsOpen S)
    (hfS : ∀ x, f x ∈ S) (hgf : ∀ x, g (f x) = x) (hfg : ∀ p ∈ S, f (g p) = p)
    (hf : Continuous f) (hg : ContinuousOn g S) : IsOpenEmbedding f :=
  (parametrizationChart f g S hS hfS hgf hfg hf hg).symm.to_isOpenEmbedding rfl

end ChartTools

section CoverAtlas

variable {X : Type u} [TopologicalSpace X] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type w}

/-- A chart of a covering family with holomorphic transitions is a holomorphic local
diffeomorphism on its target, in both directions. -/
theorem coverAtlas_chart_holomorphic (c : ι → OpenPartialHomeomorph X E)
    (hcov : ∀ x, ∃ i, x ∈ (c i).source)
    (htrans : ∀ i j, ContDiffOn ℂ 1 ((c i).symm.trans (c j)) ((c i).symm.trans (c j)).source)
    (i : ι) :
    letI := ComplexManifold.coverAtlas c hcov
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (c i) (c i).source ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (c i).symm (c i).target := by
  let _ := ComplexManifold.coverAtlas c hcov
  have := ComplexManifold.coverAtlas_isManifold c hcov htrans
  have hm : c i ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 X :=
    (contDiffGroupoid 1 𝓘(ℂ, E)).subset_maximalAtlas ⟨i, rfl⟩
  exact ⟨contMDiffOn_of_mem_maximalAtlas hm, contMDiffOn_symm_of_mem_maximalAtlas hm⟩

/-- The inverse of a chart with full target is a holomorphic local diffeomorphism. -/
theorem coverAtlas_symm_localDiffeomorph (c : ι → OpenPartialHomeomorph X E)
    (hcov : ∀ x, ∃ i, x ∈ (c i).source)
    (htrans : ∀ i j, ContDiffOn ℂ 1 ((c i).symm.trans (c j)) ((c i).symm.trans (c j)).source)
    (i : ι) (ht : (c i).target = univ) :
    letI := ComplexManifold.coverAtlas c hcov
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (c i).symm := by
  let _ := ComplexManifold.coverAtlas c hcov
  obtain ⟨h1, h2⟩ := coverAtlas_chart_holomorphic c hcov htrans i
  intro x
  refine ⟨{ toPartialEquiv := (c i).symm.toPartialEquiv
            open_source := (c i).open_target
            open_target := (c i).open_source
            contMDiffOn_toFun := h2
            contMDiffOn_invFun := h1 }, ?_, fun _ _ => rfl⟩
  show x ∈ (c i).target
  rw [ht]; exact mem_univ x

end CoverAtlas

/-- The projective line of complex lines in `ℂ²`. -/
abbrev Line := Geometry.Toric.A2.CP 1
/-- The fibre of the tautological bundle: the line itself. -/
abbrev LineFiber (l : Line) := l.submodule
/-- The total space of the tautological line bundle `O(-1)`. -/
abbrev Tautological := {p : Line × (Fin 2 → ℂ) // p.2 ∈ p.1.submodule}

theorem mem_projectiveSouth_submodule (z a : ℂ) :
    a • ![1, z] ∈ (Geometry.Toric.A2.projectiveSouth z).submodule := by
  rw [Geometry.Toric.A2.projectiveSouth, Projectivization.submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem mem_projectiveNorth_submodule (w c : ℂ) :
    c • ![w, 1] ∈ (Geometry.Toric.A2.projectiveNorth w).submodule := by
  rw [Geometry.Toric.A2.projectiveNorth, Projectivization.submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A vector on the line `[1 : z]` is `v₀ (1, z)`. -/
theorem eq_of_mem_projectiveSouth (z : ℂ) (v : Fin 2 → ℂ)
    (hv : v ∈ (Geometry.Toric.A2.projectiveSouth z).submodule) : v = v 0 • ![1, z] := by
  rw [Geometry.Toric.A2.projectiveSouth, Projectivization.submodule_mk,
    Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  funext i; fin_cases i <;> simp

/-- A vector on the line `[w : 1]` is `v₁ (w, 1)`. -/
theorem eq_of_mem_projectiveNorth (w : ℂ) (v : Fin 2 → ℂ)
    (hv : v ∈ (Geometry.Toric.A2.projectiveNorth w).submodule) : v = v 1 • ![w, 1] := by
  rw [Geometry.Toric.A2.projectiveNorth, Projectivization.submodule_mk,
    Submodule.mem_span_singleton] at hv
  obtain ⟨a, rfl⟩ := hv
  funext i; fin_cases i <;> simp

open Geometry.Toric.A2 in
theorem southChart_south_of_mem {l : Line} (hl : l ∈ range projectiveSouth) :
    projectiveSouth (southChart l) = l := by
  obtain ⟨z, rfl⟩ := hl; rw [southChart_projectiveSouth]

open Geometry.Toric.A2 in
theorem northChart_north_of_mem {l : Line} (hl : l ∈ range projectiveNorth) :
    projectiveNorth (northChart l) = l := by
  obtain ⟨z, rfl⟩ := hl; rw [northChart_projectiveNorth]

open Geometry.Toric.A2 in
theorem isOpen_range_projectiveSouth : IsOpen (range projectiveSouth) :=
  isOpenEmbedding_projectiveSouth.isOpen_range

open Geometry.Toric.A2 in
theorem isOpen_range_projectiveNorth : IsOpen (range projectiveNorth) :=
  isOpenEmbedding_projectiveNorth.isOpen_range

open Geometry.Toric.A2 in
theorem continuousOn_southChart : ContinuousOn southChart (range projectiveSouth) := by
  rw [← southChart_source]; exact southChart.continuousOn

open Geometry.Toric.A2 in
theorem continuousOn_northChart : ContinuousOn northChart (range projectiveNorth) := by
  rw [← northChart_source]; exact northChart.continuousOn

section TautologicalLine

open Geometry.Toric.A2

/-- The north chart `(z, a) ↦ ([1 : z], a (1, z))` of `O(-1)`. -/
def tautologicalNorth (z a : ℂ) : Tautological :=
  ⟨(Geometry.Toric.A2.projectiveSouth z, a • ![1,z]), mem_projectiveSouth_submodule z a⟩

/-- The south chart `(w, c) ↦ ([w : 1], c (w, 1))` of `O(-1)`. -/
def tautologicalSouth (w c : ℂ) : Tautological :=
  ⟨(Geometry.Toric.A2.projectiveNorth w, c • ![w,1]), mem_projectiveNorth_submodule w c⟩

theorem continuous_tautologicalNorth : Continuous (Function.uncurry tautologicalNorth) := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_projectiveSouth.comp continuous_fst).prodMk ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem continuous_tautologicalSouth : Continuous (Function.uncurry tautologicalSouth) := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_projectiveNorth.comp continuous_fst).prodMk ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The north chart of `O(-1)`. -/
def tautologicalNorthChart : OpenPartialHomeomorph Tautological (ℂ × ℂ) :=
  parametrizationChart (Function.uncurry tautologicalNorth)
    (fun p => (southChart p.val.1, p.val.2 0)) {p | p.val.1 ∈ range projectiveSouth}
    (isOpen_range_projectiveSouth.preimage (continuous_fst.comp continuous_subtype_val))
    (fun x => ⟨x.1, rfl⟩)
    (fun x => by
      obtain ⟨z, a⟩ := x
      simp [tautologicalNorth, southChart_projectiveSouth])
    (fun p hp => by
      apply Subtype.ext
      have h1 := southChart_south_of_mem hp
      refine Prod.ext h1 ?_
      simp only [Function.uncurry_apply_pair, tautologicalNorth]
      have := eq_of_mem_projectiveSouth (southChart p.val.1) p.val.2 (by rw [h1]; exact p.2)
      exact this.symm)
    continuous_tautologicalNorth
    ((continuousOn_southChart.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      fun p hp => hp).prodMk
      ((continuous_apply 0).comp (continuous_snd.comp continuous_subtype_val)).continuousOn)

/-- The south chart of `O(-1)`. -/
def tautologicalSouthChart : OpenPartialHomeomorph Tautological (ℂ × ℂ) :=
  parametrizationChart (Function.uncurry tautologicalSouth)
    (fun p => (northChart p.val.1, p.val.2 1)) {p | p.val.1 ∈ range projectiveNorth}
    (isOpen_range_projectiveNorth.preimage (continuous_fst.comp continuous_subtype_val))
    (fun x => ⟨x.1, rfl⟩)
    (fun x => by
      obtain ⟨w, c⟩ := x
      simp [tautologicalSouth, northChart_projectiveNorth])
    (fun p hp => by
      apply Subtype.ext
      have h1 := northChart_north_of_mem hp
      refine Prod.ext h1 ?_
      simp only [Function.uncurry_apply_pair, tautologicalSouth]
      have := eq_of_mem_projectiveNorth (northChart p.val.1) p.val.2 (by rw [h1]; exact p.2)
      exact this.symm)
    continuous_tautologicalSouth
    ((continuousOn_northChart.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      fun p hp => hp).prodMk
      ((continuous_apply 1).comp (continuous_snd.comp continuous_subtype_val)).continuousOn)

/-- The two charts of `O(-1)`, indexed by `Bool`. -/
def tautologicalChartFamily : Bool → OpenPartialHomeomorph Tautological (ℂ × ℂ)
  | true => tautologicalNorthChart
  | false => tautologicalSouthChart

theorem tautological_covered (p : Tautological) :
    ∃ i, p ∈ (tautologicalChartFamily i).source := by
  rcases mem_range_projectiveNorth_or_south p.val.1 with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- The line transition `(z, a) ↦ (z⁻¹, z a)`. -/
def lineTransition (x : ℂ × ℂ) : ℂ × ℂ := (x.1⁻¹, x.1 * x.2)

theorem lineTransition_holomorphic : ContDiffOn ℂ 1 lineTransition {x | x.1 ≠ 0} :=
  (contDiffOn_fst.inv fun x hx => hx).prodMk (contDiffOn_fst.mul contDiffOn_snd)

theorem tautologicalNorth_eq_south (z a : ℂ) (hz : z ≠ 0) :
    tautologicalNorth z a = tautologicalSouth z⁻¹ (z * a) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show projectiveSouth z = projectiveNorth z⁻¹
    rw [projectiveNorthSouth _ (inv_ne_zero hz), inv_inv]
  · funext i; fin_cases i <;> simp [tautologicalNorth, tautologicalSouth] <;> field_simp

theorem tautologicalSouth_eq_north (w c : ℂ) (hw : w ≠ 0) :
    tautologicalSouth w c = tautologicalNorth w⁻¹ (w * c) := by
  have := tautologicalNorth_eq_south w⁻¹ (w * c) (inv_ne_zero hw)
  rw [this, inv_inv]
  congr 1; field_simp

theorem tautologicalNorthChart_symm :
    (tautologicalNorthChart.symm : ℂ × ℂ → Tautological) = Function.uncurry tautologicalNorth :=
  rfl

theorem tautologicalSouthChart_symm :
    (tautologicalSouthChart.symm : ℂ × ℂ → Tautological) = Function.uncurry tautologicalSouth :=
  rfl

theorem tautologicalNorthChart_north (z a : ℂ) :
    tautologicalNorthChart (tautologicalNorth z a) = (z, a) := by
  simp [tautologicalNorthChart, parametrizationChart, tautologicalNorth, southChart_projectiveSouth]

theorem tautologicalSouthChart_south (w c : ℂ) :
    tautologicalSouthChart (tautologicalSouth w c) = (w, c) := by
  simp [tautologicalSouthChart, parametrizationChart, tautologicalSouth, northChart_projectiveNorth]

theorem tautologicalNorth_mem_south_iff (z a : ℂ) :
    tautologicalNorth z a ∈ tautologicalSouthChart.source ↔ z ≠ 0 := by
  constructor
  · intro h
    exact (northChart_projectiveSouth (by rw [northChart_source]; exact h)).1
  · intro hz
    rw [tautologicalNorth_eq_south z a hz]
    exact ⟨z⁻¹, rfl⟩

theorem tautologicalSouth_mem_north_iff (w c : ℂ) :
    tautologicalSouth w c ∈ tautologicalNorthChart.source ↔ w ≠ 0 := by
  constructor
  · intro h
    exact (southChart_projectiveNorth (by rw [southChart_source]; exact h)).1
  · intro hw
    rw [tautologicalSouth_eq_north w c hw]
    exact ⟨w⁻¹, rfl⟩

theorem tautological_transitions (i j : Bool) :
    ContDiffOn ℂ 1 ((tautologicalChartFamily i).symm.trans (tautologicalChartFamily j))
      ((tautologicalChartFamily i).symm.trans (tautologicalChartFamily j)).source := by
  cases i <;> cases j
  · exact (contDiff_id.contDiffOn).congr fun x _ => by
      obtain ⟨w, c⟩ := x
      exact tautologicalSouthChart_south w c
  · refine (lineTransition_holomorphic.mono fun x hx => ?_).congr fun x hx => ?_
    · obtain ⟨w, c⟩ := x
      exact (tautologicalSouth_mem_north_iff w c).1 hx.2
    · obtain ⟨w, c⟩ := x
      have hw := (tautologicalSouth_mem_north_iff w c).1 hx.2
      show tautologicalNorthChart (tautologicalSouth w c) = _
      rw [tautologicalSouth_eq_north w c hw, tautologicalNorthChart_north]
      rfl
  · refine (lineTransition_holomorphic.mono fun x hx => ?_).congr fun x hx => ?_
    · obtain ⟨z, a⟩ := x
      exact (tautologicalNorth_mem_south_iff z a).1 hx.2
    · obtain ⟨z, a⟩ := x
      have hz := (tautologicalNorth_mem_south_iff z a).1 hx.2
      show tautologicalSouthChart (tautologicalNorth z a) = _
      rw [tautologicalNorth_eq_south z a hz, tautologicalSouthChart_south]
      rfl
  · exact (contDiff_id.contDiffOn).congr fun x _ => by
      obtain ⟨z, a⟩ := x
      exact tautologicalNorthChart_north z a

/-- The complex structure of the tautological line bundle. -/
def tautologicalAtlas : Atlas (ℂ × ℂ) Tautological :=
  ⟨ComplexManifold.coverAtlas tautologicalChartFamily tautological_covered,
    ComplexManifold.coverAtlas_isManifold tautologicalChartFamily tautological_covered
      tautological_transitions⟩

/-- The two charts of `O(-1)` are holomorphic open embeddings covering it, meeting along
`(w, c) = (z⁻¹, z a)`. -/
theorem tautologicalCharts :
    IsOpenEmbedding (Function.uncurry tautologicalNorth) ∧
    IsOpenEmbedding (Function.uncurry tautologicalSouth) ∧
    Hol (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) tautologicalAtlas.charts
      (Function.uncurry tautologicalNorth) ∧
    Hol (inferInstance : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) tautologicalAtlas.charts
      (Function.uncurry tautologicalSouth) ∧
    range (Function.uncurry tautologicalNorth) ∪ range (Function.uncurry tautologicalSouth) = univ ∧
    ∀ z a w c, tautologicalNorth z a = tautologicalSouth w c ↔ z ≠ 0 ∧ w = z⁻¹ ∧ c = z*a := by
  refine ⟨tautologicalNorthChart.symm.to_isOpenEmbedding rfl,
    tautologicalSouthChart.symm.to_isOpenEmbedding rfl, ?_, ?_, ?_, ?_⟩
  · let _ := tautologicalAtlas.charts
    exact (coverAtlas_symm_localDiffeomorph tautologicalChartFamily tautological_covered
      tautological_transitions true rfl).contMDiff
  · let _ := tautologicalAtlas.charts
    exact (coverAtlas_symm_localDiffeomorph tautologicalChartFamily tautological_covered
      tautological_transitions false rfl).contMDiff
  · ext p
    simp only [mem_union, mem_range, mem_univ, iff_true]
    rcases tautological_covered p with ⟨i, hi⟩
    cases i
    · right
      refine ⟨tautologicalSouthChart p, ?_⟩
      exact tautologicalSouthChart.left_inv hi
    · left
      refine ⟨tautologicalNorthChart p, ?_⟩
      exact tautologicalNorthChart.left_inv hi
  · intro z a w c
    constructor
    · intro h
      have hz : z ≠ 0 := (tautologicalNorth_mem_south_iff z a).1 (by
        rw [h]; exact ⟨w, rfl⟩)
      rw [tautologicalNorth_eq_south z a hz] at h
      have := congrArg tautologicalSouthChart h
      rw [tautologicalSouthChart_south, tautologicalSouthChart_south] at this
      obtain ⟨h1, h2⟩ := Prod.mk.inj this
      exact ⟨hz, h1.symm, h2.symm⟩
    · rintro ⟨hz, rfl, rfl⟩
      exact tautologicalNorth_eq_south z a hz

end TautologicalLine

section TautologicalSum

open Geometry.Toric.A2

/-- The total space of `O(-1) ⊕ O(-1)`. -/
abbrev TautologicalSum :=
  {p : Line × ((Fin 2 → ℂ) × (Fin 2 → ℂ)) // p.2.1 ∈ p.1.submodule ∧ p.2.2 ∈ p.1.submodule}

/-- The north chart `(z, a, b) ↦ ([1 : z], a (1, z), b (1, z))`. -/
def sumNorth (x : Fin 3 → ℂ) : TautologicalSum :=
  ⟨(Geometry.Toric.A2.projectiveSouth (x 0), x 1 • ![1,x 0], x 2 • ![1,x 0]),
    mem_projectiveSouth_submodule _ _, mem_projectiveSouth_submodule _ _⟩

/-- The south chart `(w, c, d) ↦ ([w : 1], c (w, 1), d (w, 1))`. -/
def sumSouth (x : Fin 3 → ℂ) : TautologicalSum :=
  ⟨(Geometry.Toric.A2.projectiveNorth (x 0), x 1 • ![x 0,1], x 2 • ![x 0,1]),
    mem_projectiveNorth_submodule _ _, mem_projectiveNorth_submodule _ _⟩

theorem continuous_sumNorth : Continuous sumNorth := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_projectiveSouth.comp (continuous_apply 0)).prodMk
    ((continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)) <;>
    fin_cases i <;> simp <;> fun_prop

theorem continuous_sumSouth : Continuous sumSouth := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_projectiveNorth.comp (continuous_apply 0)).prodMk
    ((continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)) <;>
    fin_cases i <;> simp <;> fun_prop

/-- The north chart of `O(-1) ⊕ O(-1)`. -/
def sumNorthChart : OpenPartialHomeomorph TautologicalSum (Fin 3 → ℂ) :=
  parametrizationChart sumNorth
    (fun p => ![southChart p.val.1, p.val.2.1 0, p.val.2.2 0]) {p | p.val.1 ∈ range projectiveSouth}
    (isOpen_range_projectiveSouth.preimage (continuous_fst.comp continuous_subtype_val))
    (fun x => ⟨x 0, rfl⟩)
    (fun x => by
      funext i; fin_cases i <;> simp [sumNorth, southChart_projectiveSouth])
    (fun p hp => by
      apply Subtype.ext
      have h1 := southChart_south_of_mem hp
      refine Prod.ext h1 (Prod.ext ?_ ?_)
      · have := eq_of_mem_projectiveSouth (southChart p.val.1) p.val.2.1 (by rw [h1]; exact p.2.1)
        simpa [sumNorth] using this.symm
      · have := eq_of_mem_projectiveSouth (southChart p.val.1) p.val.2.2 (by rw [h1]; exact p.2.2)
        simpa [sumNorth] using this.symm)
    continuous_sumNorth
    (by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact continuousOn_southChart.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          fun p hp => hp
      · exact ((continuous_apply 0).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).continuousOn
      · exact ((continuous_apply 0).comp (continuous_snd.comp
          (continuous_snd.comp continuous_subtype_val))).continuousOn)

/-- The south chart of `O(-1) ⊕ O(-1)`. -/
def sumSouthChart : OpenPartialHomeomorph TautologicalSum (Fin 3 → ℂ) :=
  parametrizationChart sumSouth
    (fun p => ![northChart p.val.1, p.val.2.1 1, p.val.2.2 1]) {p | p.val.1 ∈ range projectiveNorth}
    (isOpen_range_projectiveNorth.preimage (continuous_fst.comp continuous_subtype_val))
    (fun x => ⟨x 0, rfl⟩)
    (fun x => by
      funext i; fin_cases i <;> simp [sumSouth, northChart_projectiveNorth])
    (fun p hp => by
      apply Subtype.ext
      have h1 := northChart_north_of_mem hp
      refine Prod.ext h1 (Prod.ext ?_ ?_)
      · have := eq_of_mem_projectiveNorth (northChart p.val.1) p.val.2.1 (by rw [h1]; exact p.2.1)
        simpa [sumSouth] using this.symm
      · have := eq_of_mem_projectiveNorth (northChart p.val.1) p.val.2.2 (by rw [h1]; exact p.2.2)
        simpa [sumSouth] using this.symm)
    continuous_sumSouth
    (by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact continuousOn_northChart.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          fun p hp => hp
      · exact ((continuous_apply 1).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).continuousOn
      · exact ((continuous_apply 1).comp (continuous_snd.comp
          (continuous_snd.comp continuous_subtype_val))).continuousOn)

/-- The two charts of `O(-1) ⊕ O(-1)`. -/
def sumChartFamily : Bool → OpenPartialHomeomorph TautologicalSum (Fin 3 → ℂ)
  | true => sumNorthChart
  | false => sumSouthChart

theorem sum_covered (p : TautologicalSum) : ∃ i, p ∈ (sumChartFamily i).source := by
  rcases mem_range_projectiveNorth_or_south p.val.1 with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem sumNorth_eq_south (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) : sumNorth x = sumSouth (transition x) := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show projectiveSouth (x 0) = projectiveNorth (x 0)⁻¹
    rw [projectiveNorthSouth _ (inv_ne_zero hx), inv_inv]
  · funext i; fin_cases i <;> simp [sumNorth, sumSouth, transition] <;> field_simp
  · funext i; fin_cases i <;> simp [sumNorth, sumSouth, transition] <;> field_simp

theorem sumSouth_eq_north (y : Fin 3 → ℂ) (hy : y 0 ≠ 0) : sumSouth y = sumNorth (transition y) := by
  rw [sumNorth_eq_south (transition y) (transition_zero_ne y hy), transition_inverse y hy]

theorem sumNorthChart_north (x : Fin 3 → ℂ) : sumNorthChart (sumNorth x) = x := by
  funext i; fin_cases i <;> simp [sumNorthChart, parametrizationChart, sumNorth,
    southChart_projectiveSouth]

theorem sumSouthChart_south (y : Fin 3 → ℂ) : sumSouthChart (sumSouth y) = y := by
  funext i; fin_cases i <;> simp [sumSouthChart, parametrizationChart, sumSouth,
    northChart_projectiveNorth]

theorem sumNorth_mem_south_iff (x : Fin 3 → ℂ) : sumNorth x ∈ sumSouthChart.source ↔ x 0 ≠ 0 := by
  constructor
  · intro h
    exact (northChart_projectiveSouth (by rw [northChart_source]; exact h)).1
  · intro hx
    rw [sumNorth_eq_south x hx]
    exact ⟨_, rfl⟩

theorem sumSouth_mem_north_iff (y : Fin 3 → ℂ) : sumSouth y ∈ sumNorthChart.source ↔ y 0 ≠ 0 := by
  constructor
  · intro h
    exact (southChart_projectiveNorth (by rw [southChart_source]; exact h)).1
  · intro hy
    rw [sumSouth_eq_north y hy]
    exact ⟨_, rfl⟩

theorem sum_transitions (i j : Bool) :
    ContDiffOn ℂ 1 ((sumChartFamily i).symm.trans (sumChartFamily j))
      ((sumChartFamily i).symm.trans (sumChartFamily j)).source := by
  cases i <;> cases j
  · exact (contDiff_id.contDiffOn).congr fun x _ => sumSouthChart_south x
  · refine (transition_holomorphic.mono fun x hx => ?_).congr fun x hx => ?_
    · exact (sumSouth_mem_north_iff x).1 hx.2
    · have hx0 := (sumSouth_mem_north_iff x).1 hx.2
      show sumNorthChart (sumSouth x) = _
      rw [sumSouth_eq_north x hx0, sumNorthChart_north]
  · refine (transition_holomorphic.mono fun x hx => ?_).congr fun x hx => ?_
    · exact (sumNorth_mem_south_iff x).1 hx.2
    · have hx0 := (sumNorth_mem_south_iff x).1 hx.2
      show sumSouthChart (sumNorth x) = _
      rw [sumNorth_eq_south x hx0, sumSouthChart_south]
  · exact (contDiff_id.contDiffOn).congr fun x _ => sumNorthChart_north x

/-- The complex structure of `O(-1) ⊕ O(-1)`. -/
def tautologicalSumAtlas : Atlas (Fin 3 → ℂ) TautologicalSum :=
  ⟨ComplexManifold.coverAtlas sumChartFamily sum_covered,
    ComplexManifold.coverAtlas_isManifold sumChartFamily sum_covered sum_transitions⟩

theorem sumNorth_localDiffeomorph :
    letI := tautologicalSumAtlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 sumNorth :=
  coverAtlas_symm_localDiffeomorph sumChartFamily sum_covered sum_transitions true rfl

theorem sumSouth_localDiffeomorph :
    letI := tautologicalSumAtlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 sumSouth :=
  coverAtlas_symm_localDiffeomorph sumChartFamily sum_covered sum_transitions false rfl

/-- The two charts of `O(-1) ⊕ O(-1)` are holomorphic open embeddings covering it and meeting
exactly along the transition. -/
theorem tautologicalSumCharts : IsOpenEmbedding sumNorth ∧ IsOpenEmbedding sumSouth ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) tautologicalSumAtlas.charts sumNorth ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) tautologicalSumAtlas.charts sumSouth ∧
    range sumNorth ∪ range sumSouth = univ ∧
    ∀ x y, sumNorth x = sumSouth y ↔ x 0 ≠ 0 ∧ y = transition x := by
  refine ⟨sumNorthChart.symm.to_isOpenEmbedding rfl, sumSouthChart.symm.to_isOpenEmbedding rfl,
    ?_, ?_, ?_, ?_⟩
  · let _ := tautologicalSumAtlas.charts
    exact sumNorth_localDiffeomorph.contMDiff
  · let _ := tautologicalSumAtlas.charts
    exact sumSouth_localDiffeomorph.contMDiff
  · ext p
    simp only [mem_union, mem_range, mem_univ, iff_true]
    rcases sum_covered p with ⟨i, hi⟩
    cases i
    · exact Or.inr ⟨sumSouthChart p, sumSouthChart.left_inv hi⟩
    · exact Or.inl ⟨sumNorthChart p, sumNorthChart.left_inv hi⟩
  · intro x y
    constructor
    · intro h
      have hx : x 0 ≠ 0 := (sumNorth_mem_south_iff x).1 (by rw [h]; exact ⟨y 0, rfl⟩)
      refine ⟨hx, ?_⟩
      rw [sumNorth_eq_south x hx] at h
      have := congrArg sumSouthChart h
      rw [sumSouthChart_south, sumSouthChart_south] at this
      exact this.symm
    · rintro ⟨hx, rfl⟩
      exact sumNorth_eq_south x hx

end TautologicalSum

section TotalSpace

theorem sumNorth_overlap (a : TwoChartOverlap) : sumNorth (overlapLeft a) = sumSouth (overlapRight a) :=
  sumNorth_eq_south a.1 a.2

/-- The two-chart carrier is biholomorphic to `O(-1) ⊕ O(-1)`. -/
def twoChartTotalDiffeomorph :
    letI := twoChartAtlas.charts
    letI := tautologicalSumAtlas.charts
    {D : Diffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) TwoChartSpace TautologicalSum 1 //
      (D : TwoChartSpace → TautologicalSum) = Glue.lift sumNorth sumSouth sumNorth_overlap} :=
  letI := tautologicalSumAtlas.charts
  haveI := tautologicalSumAtlas.manifold
  ComplexManifold.glueDiffeomorph overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding
    overlapHolomorphic_two sumNorth sumSouth sumNorth_overlap sumNorth_localDiffeomorph
    sumSouth_localDiffeomorph tautologicalSumCharts.1.injective tautologicalSumCharts.2.1.injective
    tautologicalSumCharts.2.2.2.2.1 (fun x y h => by
      obtain ⟨hx, rfl⟩ := (tautologicalSumCharts.2.2.2.2.2 x y).1 h
      exact ⟨⟨x, hx⟩, rfl, rfl⟩)

/-- **Comparison of total spaces**: the two-chart carrier is `O(-1) ⊕ O(-1)`. -/
def twoChartTotalSpace : TwoChartSpace ≃ₜ TautologicalSum :=
  letI := twoChartAtlas.charts
  letI := tautologicalSumAtlas.charts
  twoChartTotalDiffeomorph.1.toHomeomorph

theorem twoChartTotalSpace_apply (z : TwoChartSpace) :
    twoChartTotalSpace z = Glue.lift sumNorth sumSouth sumNorth_overlap z :=
  congrFun twoChartTotalDiffeomorph.2 z

/-- The comparison is biholomorphic and sends the two charts to the two bundle charts. -/
theorem twoChartTotalSpace_spec :
    Bihol twoChartAtlas.charts tautologicalSumAtlas.charts twoChartTotalSpace ∧
    twoChartTotalSpace ∘ chart₀ = sumNorth ∧ twoChartTotalSpace ∘ chart₁ = sumSouth := by
  refine ⟨?_, funext fun x => ?_, funext fun x => ?_⟩
  · let _ := twoChartAtlas.charts
    let _ := tautologicalSumAtlas.charts
    exact ⟨twoChartTotalDiffeomorph.1.contMDiff, twoChartTotalDiffeomorph.1.symm.contMDiff⟩
  · simp [twoChartTotalSpace_apply, chart₀]
  · simp [twoChartTotalSpace_apply, chart₁]

end TotalSpace

section ZeroSection

open Geometry.Toric.A2

/-- The point `(l, 0, 0)` of `O(-1) ⊕ O(-1)`. -/
def sumZero (l : Line) : TautologicalSum := ⟨(l,0,0),by simp⟩

/-- The zero section of the two-chart carrier. -/
def zeroSection (l : Line) : TwoChartSpace := twoChartTotalSpace.symm ⟨(l,0,0),by simp⟩

theorem sumNorth_zero (z : ℂ) : sumNorth ![z,0,0] = sumZero (projectiveSouth z) := by
  apply Subtype.ext; simp [sumNorth, sumZero]

theorem sumSouth_zero (w : ℂ) : sumSouth ![w,0,0] = sumZero (projectiveNorth w) := by
  apply Subtype.ext; simp [sumSouth, sumZero]

theorem zeroSection_south (z : ℂ) : zeroSection (projectiveSouth z) = chart₀ ![z,0,0] := by
  rw [zeroSection, Homeomorph.symm_apply_eq]
  have := congrFun twoChartTotalSpace_spec.2.1 ![z,0,0]
  simp only [comp_apply] at this
  rw [this, sumNorth_zero]; rfl

theorem zeroSection_north (w : ℂ) : zeroSection (projectiveNorth w) = chart₁ ![w,0,0] := by
  rw [zeroSection, Homeomorph.symm_apply_eq]
  have := congrFun twoChartTotalSpace_spec.2.2 ![w,0,0]
  simp only [comp_apply] at this
  rw [this, sumSouth_zero]; rfl

instance lineIsManifoldOne : IsManifold 𝓘(ℂ,ℂ) 1 Line := IsManifold.of_le le_top

theorem sumZero_holomorphic :
    Hol (inferInstance : ChartedSpace ℂ Line) tautologicalSumAtlas.charts sumZero := by
  let _ := tautologicalSumAtlas.charts
  have hN : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 sumNorth := tautologicalSumCharts.2.2.1
  have hS : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 sumSouth := tautologicalSumCharts.2.2.2.1
  have hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun z : ℂ => ![z,0,0]) := by
    apply ContDiff.contMDiff
    exact contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hsc : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 southChart southChart.source :=
    contMDiffOn_of_mem_maximalAtlas ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas (Or.inr rfl))
  have hnc : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 northChart northChart.source :=
    contMDiffOn_of_mem_maximalAtlas ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas (Or.inl rfl))
  intro l
  rcases mem_range_projectiveNorth_or_south l with h | h
  · have h1 : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun l => sumSouth ![northChart l, 0, 0])
        northChart.source :=
      hS.comp_contMDiffOn (hg.comp_contMDiffOn hnc)
    have h2 := h1.contMDiffAt (northChart.open_source.mem_nhds (by rw [northChart_source]; exact h))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [northChart.open_source.mem_nhds (by rw [northChart_source]; exact h)] with l' hl'
    rw [northChart_source] at hl'
    rw [sumSouth_zero, northChart_north_of_mem hl']
  · have h1 : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun l => sumNorth ![southChart l, 0, 0])
        southChart.source :=
      hN.comp_contMDiffOn (hg.comp_contMDiffOn hsc)
    have h2 := h1.contMDiffAt (southChart.open_source.mem_nhds (by rw [southChart_source]; exact h))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [southChart.open_source.mem_nhds (by rw [southChart_source]; exact h)] with l' hl'
    rw [southChart_source] at hl'
    rw [sumNorth_zero, southChart_south_of_mem hl']

theorem zeroSection_eq : zeroSection = twoChartTotalSpace.symm ∘ sumZero := rfl

/-- **The zero-section embedding** is a holomorphic embedding given in the two charts by
`z ↦ (z, 0, 0)`. -/
theorem zeroSection_spec : IsEmbedding zeroSection ∧
    Hol (inferInstance : ChartedSpace ℂ Line) twoChartAtlas.charts zeroSection ∧
    (∀ z, zeroSection (Geometry.Toric.A2.projectiveSouth z) = chart₀ ![z,0,0]) ∧
    ∀ w, zeroSection (Geometry.Toric.A2.projectiveNorth w) = chart₁ ![w,0,0] := by
  refine ⟨?_, ?_, zeroSection_south, zeroSection_north⟩
  · rw [zeroSection_eq]
    refine twoChartTotalSpace.symm.isEmbedding.comp ?_
    exact Function.LeftInverse.isEmbedding (f := fun p : TautologicalSum => p.val.1)
      (fun l => rfl) (continuous_fst.comp continuous_subtype_val)
      (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _)
  · rw [zeroSection_eq]
    exact hol_comp _ _ _ sumZero_holomorphic twoChartTotalSpace_spec.1.2

/-- **The zero section is compact.** -/
theorem compactZeroSection : IsCompact (range zeroSection) :=
  isCompact_range zeroSection_spec.1.continuous

end ZeroSection

section NormalQuotient

open Geometry.Toric.A2

/-- The fibre coordinates of `O(-1) ⊕ O(-1)`. -/
def tautSumFibre (p : TautologicalSum) : (Fin 2 → ℂ) × (Fin 2 → ℂ) := p.val.2

/-- The chart representation of the fibre coordinates over `[1 : z]`. -/
def fibreNorth (x : Fin 3 → ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) := (x 1 • ![1, x 0], x 2 • ![1, x 0])

/-- The chart representation of the fibre coordinates over `[w : 1]`. -/
def fibreSouth (x : Fin 3 → ℂ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) := (x 1 • ![x 0, 1], x 2 • ![x 0, 1])

theorem contDiff_fibreNorth : ContDiff ℂ 1 fibreNorth := by
  unfold fibreNorth
  refine ContDiff.prodMk ?_ ?_ <;> refine contDiff_pi.2 fun i => ?_ <;> fin_cases i <;>
    simp <;> fun_prop

theorem contDiff_fibreSouth : ContDiff ℂ 1 fibreSouth := by
  unfold fibreSouth
  refine ContDiff.prodMk ?_ ?_ <;> refine contDiff_pi.2 fun i => ?_ <;> fin_cases i <;>
    simp <;> fun_prop

theorem tautSumFibre_north (x : Fin 3 → ℂ) : tautSumFibre (sumNorth x) = fibreNorth x := rfl
theorem tautSumFibre_south (x : Fin 3 → ℂ) : tautSumFibre (sumSouth x) = fibreSouth x := rfl

theorem tautSumFibre_holomorphic :
    Hol tautologicalSumAtlas.charts
      (inferInstance : ChartedSpace ((Fin 2 → ℂ) × (Fin 2 → ℂ)) ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
      tautSumFibre := by
  let _ := tautologicalSumAtlas.charts
  obtain ⟨hN1, -⟩ := coverAtlas_chart_holomorphic sumChartFamily sum_covered sum_transitions true
  obtain ⟨hS1, -⟩ := coverAtlas_chart_holomorphic sumChartFamily sum_covered sum_transitions false
  intro p
  rcases sum_covered p with ⟨i, hi⟩
  cases i
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × (Fin 2 → ℂ)) 1
        (fibreSouth ∘ sumSouthChart) sumSouthChart.source :=
      contDiff_fibreSouth.contMDiff.comp_contMDiffOn hS1
    refine (h1.contMDiffAt (sumSouthChart.open_source.mem_nhds hi)).congr_of_eventuallyEq ?_
    filter_upwards [sumSouthChart.open_source.mem_nhds hi] with q hq
    show tautSumFibre q = fibreSouth (sumSouthChart q)
    conv_lhs => rw [← sumSouthChart.left_inv hq]
    rfl
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, (Fin 2 → ℂ) × (Fin 2 → ℂ)) 1
        (fibreNorth ∘ sumNorthChart) sumNorthChart.source :=
      contDiff_fibreNorth.contMDiff.comp_contMDiffOn hN1
    refine (h1.contMDiffAt (sumNorthChart.open_source.mem_nhds hi)).congr_of_eventuallyEq ?_
    filter_upwards [sumNorthChart.open_source.mem_nhds hi] with q hq
    show tautSumFibre q = fibreNorth (sumNorthChart q)
    conv_lhs => rw [← sumNorthChart.left_inv hq]
    rfl

/-- The fibre coordinates of the two-chart carrier. -/
def normalFibreMap (z : TwoChartSpace) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  tautSumFibre (twoChartTotalSpace z)

theorem normalFibreMap_holomorphic :
    Hol twoChartAtlas.charts
      (inferInstance : ChartedSpace ((Fin 2 → ℂ) × (Fin 2 → ℂ)) ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
      normalFibreMap :=
  hol_comp _ _ _ twoChartTotalSpace_spec.1.1 tautSumFibre_holomorphic

theorem normalFibreMap_chart₀ (x : Fin 3 → ℂ) : normalFibreMap (chart₀ x) = fibreNorth x := by
  have := congrFun twoChartTotalSpace_spec.2.1 x
  simp only [comp_apply] at this
  rw [normalFibreMap, this]; rfl

theorem normalFibreMap_chart₁ (x : Fin 3 → ℂ) : normalFibreMap (chart₁ x) = fibreSouth x := by
  have := congrFun twoChartTotalSpace_spec.2.2 x
  simp only [comp_apply] at this
  rw [normalFibreMap, this]; rfl

theorem fderiv_fibre_aux (a b : Fin 2 → ℂ) (x v : Fin 3 → ℂ) (hx1 : x 1 = 0) (hx2 : x 2 = 0) :
    fderiv ℂ (fun y : Fin 3 → ℂ => (y 1 • (a + y 0 • b), y 2 • (a + y 0 • b))) x v =
      (v 1 • (a + x 0 • b), v 2 • (a + x 0 • b)) := by
  have hu : HasFDerivAt (fun y : Fin 3 → ℂ => a + y 0 • b)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).smulRight b) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).hasFDerivAt.smul_const b).const_add a
  have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).hasFDerivAt
    (x := x)).smul hu
  have h2 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt
    (x := x)).smul hu
  have h : HasFDerivAt (fun y : Fin 3 → ℂ => (y 1 • (a + y 0 • b), y 2 • (a + y 0 • b))) _ x :=
    h1.prodMk h2
  rw [h.fderiv]
  simp [hx1, hx2]

theorem fderiv_fibreNorth_zero (z : ℂ) (v : Fin 3 → ℂ) :
    fderiv ℂ fibreNorth ![z,0,0] v = (v 1 • ![1, z], v 2 • ![1, z]) := by
  have hfn : fibreNorth = fun y : Fin 3 → ℂ =>
      (y 1 • (![1, 0] + y 0 • ![0, 1]), y 2 • (![1, 0] + y 0 • ![0, 1])) := by
    funext y; simp only [fibreNorth]; congr 2 <;> funext i <;> fin_cases i <;> simp
  rw [hfn, fderiv_fibre_aux _ _ _ _ (by simp) (by simp)]
  congr 2 <;> funext i <;> fin_cases i <;> simp

theorem fderiv_fibreSouth_zero (w : ℂ) (v : Fin 3 → ℂ) :
    fderiv ℂ fibreSouth ![w,0,0] v = (v 1 • ![w, 1], v 2 • ![w, 1]) := by
  have hfn : fibreSouth = fun y : Fin 3 → ℂ =>
      (y 1 • (![0, 1] + y 0 • ![1, 0]), y 2 • (![0, 1] + y 0 • ![1, 0])) := by
    funext y; simp only [fibreSouth]; congr 2 <;> funext i <;> fin_cases i <;> simp
  rw [hfn, fderiv_fibre_aux _ _ _ _ (by simp) (by simp)]
  congr 2 <;> funext i <;> fin_cases i <;> simp

/-- The local computation of the zero section and of the fibre coordinates in one chart: the
tangent line of the zero section is the image of the first coordinate direction, and the
differential of the fibre coordinates reads off the two remaining coordinates. -/
theorem normal_local_model (c : (Fin 3 → ℂ) → TwoChartSpace)
    (hc : letI := twoChartAtlas.charts
      IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 c)
    (b : ℂ → Line) (χ : OpenPartialHomeomorph Line ℂ) (hχ : χ ∈ atlas ℂ Line)
    (hχs : χ.source = range b) (hχt : χ.target = univ) (hb : ∀ z, χ.symm z = b z)
    (hzc : ∀ z, zeroSection (b z) = c ![z,0,0])
    (f : (Fin 3 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (hf : ContDiff ℂ 1 f)
    (hFc : ∀ x, normalFibreMap (c x) = f x) (u : ℂ → Fin 2 → ℂ)
    (hdf : ∀ z v, fderiv ℂ f ![z,0,0] v = (v 1 • u z, v 2 • u z)) (z : ℂ) :
    letI := twoChartAtlas.charts
    (∀ w : Fin 3 → ℂ, w ∈ range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection (b z)) ↔
      ∃ t : ℂ, w = mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c ![z,0,0] (Pi.single 0 t)) ∧
    (∀ v : Fin 3 → ℂ, mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap
        (zeroSection (b z)) (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c ![z,0,0] v) =
        (v 1 • u z, v 2 • u z)) ∧
    Bijective (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c ![z,0,0]) := by
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  set x : Fin 3 → ℂ := ![z,0,0]
  have hcm : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x :=
    (hc x).mdifferentiableAt one_ne_zero
  have hFm : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap (c x) :=
    (normalFibreMap_holomorphic (c x)).mdifferentiableAt one_ne_zero
  have hD : Bijective (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x) := by
    have h := IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hc x) one_ne_zero
    rw [← h, ContinuousLinearEquiv.coe_coe]
    exact ((hc x).mfderivToContinuousLinearEquiv one_ne_zero).bijective
  have hform : ∀ v : Fin 3 → ℂ, mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap
      (zeroSection (b z)) (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x v) =
      (v 1 • u z, v 2 • u z) := by
    intro v
    have h1 := mfderiv_comp x hFm hcm
    have h2 : normalFibreMap ∘ c = f := funext hFc
    rw [h2, mfderiv_eq_fderiv] at h1
    have h3 := DFunLike.congr_fun h1 v
    rw [hzc]
    exact h3.symm.trans (hdf z v)
  refine ⟨fun w => ?_, hform, hD⟩
  -- the zero section near `b z`
  have hbz : b z ∈ χ.source := by rw [hχs]; exact ⟨z, rfl⟩
  have hχbz : χ (b z) = z := by rw [← hb z, χ.right_inv (by rw [hχt]; trivial)]
  set g₀ : ℂ → Fin 3 → ℂ := fun t => ![t,0,0]
  have hg₀ : ContDiff ℂ 1 g₀ := contDiff_pi.2 fun i => by fin_cases i <;> simp [g₀] <;> fun_prop
  have hg₀d : ∀ t, fderiv ℂ g₀ z t = Pi.single 0 t := by
    intro t
    have : g₀ = fun s => (Pi.single 0 s : Fin 3 → ℂ) := by
      funext s; funext i; fin_cases i <;> simp [g₀]
    rw [this]
    have hl : (fun s : ℂ => (Pi.single 0 s : Fin 3 → ℂ)) =
        ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) 0 := by
      funext s; rfl
    rw [hl, ContinuousLinearMap.fderiv]
    rfl
  have hev : zeroSection =ᶠ[𝓝 (b z)] c ∘ g₀ ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hbz] with l hl
    have : b (χ l) = l := by rw [← hb, χ.left_inv hl]
    simp only [comp_apply, g₀]
    rw [← hzc, this]
  have hχm : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z) := by
    have := contMDiffOn_of_mem_maximalAtlas (n := 1)
      ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas hχ)
    exact (this.contMDiffAt (χ.open_source.mem_nhds hbz)).mdifferentiableAt one_ne_zero
  have hbm : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b z := by
    have := contMDiffOn_symm_of_mem_maximalAtlas (n := 1)
      ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas hχ)
    have h' := (this.contMDiffAt (χ.open_target.mem_nhds (by rw [hχt]; trivial)) (x := z))
    have hfun : (χ.symm : ℂ → Line) = b := funext hb
    rw [hfun] at h'
    exact h'.mdifferentiableAt one_ne_zero
  have hsurj : Surjective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z)) := by
    intro t
    refine ⟨mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b z (t : ℂ), ?_⟩
    have h1 := mfderiv_comp z hχm hbm
    have h2 : χ ∘ b = id := by
      funext t'; simp only [comp_apply, id]; rw [← hb, χ.right_inv (by rw [hχt]; trivial)]
    rw [h2, mfderiv_id] at h1
    have h3 := DFunLike.congr_fun h1 (t : ℂ)
    exact h3.symm
  have hg₀m : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) g₀ (χ (b z)) :=
    (hg₀.contMDiff.mdifferentiableAt one_ne_zero)
  have hcm' : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c (g₀ (χ (b z))) := by
    rw [hχbz]; exact hcm
  have hcomp : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection (b z) =
      (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x).comp
        ((fderiv ℂ g₀ z).comp (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z))) := by
    rw [hev.mfderiv_eq]
    rw [mfderiv_comp (b z) hcm' (hg₀m.comp (b z) hχm), mfderiv_comp (b z) hg₀m hχm,
      mfderiv_eq_fderiv, comp_apply, hχbz]
    rfl
  rw [hcomp]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z) t, ?_⟩
    exact congrArg (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x)
      (hg₀d (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z) t))
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := hsurj t
    refine ⟨t', ?_⟩
    exact congrArg (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) c x)
      ((hg₀d (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) χ (b z) t')).trans (congrArg _ ht'))

theorem chart₀_localDiffeomorph :
    letI := twoChartAtlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 chart₀ :=
  (ComplexManifold.holomorphic_gluing overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding
    overlapHolomorphic_two).2.1

theorem chart₁_localDiffeomorph :
    letI := twoChartAtlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 chart₁ :=
  (ComplexManifold.holomorphic_gluing overlapLeft_isOpenEmbedding overlapRight_isOpenEmbedding
    overlapHolomorphic_two).2.2

/-- The differential of the fibre coordinates along the zero section. -/
def normalDiff (l : Line) :=
  letI := twoChartAtlas.charts
  mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap (zeroSection l)

/-- At every point of the zero section there are linear coordinates `D` in which its tangent line
is the first axis and the differential of the fibre coordinates reads off the other two. -/
theorem normal_local_exists (l : Line) :
    letI := twoChartAtlas.charts
    ∃ D : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ), ∃ u : Fin 2 → ℂ, Bijective D ∧ u ≠ 0 ∧
      l.submodule = ℂ ∙ u ∧
      (∀ w : Fin 3 → ℂ, w ∈ range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l) ↔
        ∃ t : ℂ, w = D (Pi.single 0 t)) ∧
      ∀ v : Fin 3 → ℂ, normalDiff l (D v) = (v 1 • u, v 2 • u) := by
  let _ := twoChartAtlas.charts
  rcases mem_range_projectiveNorth_or_south l with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := normal_local_model chart₁ chart₁_localDiffeomorph projectiveNorth northChart
      (Or.inl rfl) northChart_source northChart_target northChart_symm_apply zeroSection_north
      fibreSouth contDiff_fibreSouth normalFibreMap_chart₁ (fun w => ![w, 1])
      fderiv_fibreSouth_zero w
    refine ⟨mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) chart₁ ![w,0,0], ![w, 1], h3, ?_, ?_, h1, h2⟩
    · intro h; have := congrFun h 1; simp at this
    · rw [projectiveNorth, Projectivization.submodule_mk]
  · obtain ⟨h1, h2, h3⟩ := normal_local_model chart₀ chart₀_localDiffeomorph projectiveSouth southChart
      (Or.inr rfl) southChart_source southChart_target southChart_symm_apply zeroSection_south
      fibreNorth contDiff_fibreNorth normalFibreMap_chart₀ (fun z => ![1, z])
      fderiv_fibreNorth_zero z
    refine ⟨mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) chart₀ ![z,0,0], ![1, z], h3, ?_, ?_, h1, h2⟩
    · intro h; have := congrFun h 0; simp at this
    · rw [projectiveSouth, Projectivization.submodule_mk]

theorem normalDiff_mem (l : Line) (w : Fin 3 → ℂ) :
    (normalDiff l w).1 ∈ l.submodule ∧ (normalDiff l w).2 ∈ l.submodule := by
  obtain ⟨D, u, hD, -, hL, -, hΨ⟩ := normal_local_exists l
  obtain ⟨v, rfl⟩ := hD.2 w
  rw [hΨ, hL]
  exact ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)⟩

theorem normalDiff_eq_zero_iff (l : Line) (w : Fin 3 → ℂ) :
    letI := twoChartAtlas.charts
    normalDiff l w = 0 ↔ ∃ t : ℂ, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t = w := by
  let _ := twoChartAtlas.charts
  obtain ⟨D, u, hD, hu, -, hr, hΨ⟩ := normal_local_exists l
  obtain ⟨v, rfl⟩ := hD.2 w
  have hr' : (∃ t : ℂ, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t = D v) ↔
      ∃ t, D v = D (Pi.single 0 t) := hr (D v)
  rw [hr', hΨ]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hv1 : v 1 = 0 := (smul_eq_zero.1 h1).resolve_right hu
    have hv2 : v 2 = 0 := (smul_eq_zero.1 h2).resolve_right hu
    refine ⟨v 0, congrArg D ?_⟩
    funext i; fin_cases i <;> simp [hv1, hv2]
  · rintro ⟨t, ht⟩
    have := hD.1 ht
    rw [this]
    simp only [Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), zero_smul]
    rfl

theorem mem_zeroRange_iff (l : Line) (w : Fin 3 → ℂ) :
    letI := twoChartAtlas.charts
    w ∈ LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l).toLinearMap ↔
      ∃ t : ℂ, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t = w :=
  Iff.rfl

/-- The holomorphic normal fibre of the zero section. -/
abbrev NormalFiber (l : Line) :=
  letI := twoChartAtlas.charts
  (Fin 3 → ℂ) ⧸ LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l).toLinearMap

/-- The differential of the fibre coordinates on the normal fibre. -/
def normalLift (l : Line) : NormalFiber l →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) := by
  let _ := twoChartAtlas.charts
  exact Submodule.liftQ _ (normalDiff l).toLinearMap
    (fun w hw => (normalDiff_eq_zero_iff l w).2 ((mem_zeroRange_iff l w).1 hw))

theorem normalLift_mk (l : Line) (w : Fin 3 → ℂ) :
    normalLift l (Submodule.Quotient.mk w) = normalDiff l w := by
  rfl

theorem normalLift_mem (l : Line) (q : NormalFiber l) :
    (normalLift l q).1 ∈ l.submodule ∧ (normalLift l q).2 ∈ l.submodule := by
  induction q using Submodule.Quotient.induction_on with
  | H w => exact normalDiff_mem l w

/-- **The holomorphic normal quotient map**: the normal fibre of the zero section at `l` is
`L_l ⊕ L_l`, by the differential of the fibre coordinates. -/
def normalQuotientMap (l : Line) : NormalFiber l ≃ₗ[ℂ] (LineFiber l × LineFiber l) :=
  LinearEquiv.ofBijective
    (LinearMap.prod
      (LinearMap.codRestrict l.submodule ((LinearMap.fst ℂ _ _).comp (normalLift l))
        (fun q => (normalLift_mem l q).1))
      (LinearMap.codRestrict l.submodule ((LinearMap.snd ℂ _ _).comp (normalLift l))
        (fun q => (normalLift_mem l q).2)))
    (by
      let _ := twoChartAtlas.charts
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro q hq
        induction q using Submodule.Quotient.induction_on with | H w =>
        have h1 := congrArg (fun p => (p.1 : Fin 2 → ℂ)) hq
        have h2 := congrArg (fun p => (p.2 : Fin 2 → ℂ)) hq
        have h0 : normalDiff l w = 0 := by
          refine Prod.ext ?_ ?_
          · exact h1
          · exact h2
        obtain ⟨t, ht⟩ := (normalDiff_eq_zero_iff l w).1 h0
        exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_zeroRange_iff l w).2 ⟨t, ht⟩)
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        obtain ⟨D, u, hD, -, hL, -, hΨ⟩ := normal_local_exists l
        rw [hL, Submodule.mem_span_singleton] at ha hb
        obtain ⟨α, rfl⟩ := ha
        obtain ⟨β, rfl⟩ := hb
        refine ⟨Submodule.Quotient.mk (D ![0, α, β]), ?_⟩
        have h := hΨ ![0, α, β]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h)

theorem normalQuotientMap_val (l : Line) (w : Fin 3 → ℂ) :
    ((normalQuotientMap l (Submodule.Quotient.mk w)).1.val,
      (normalQuotientMap l (Submodule.Quotient.mk w)).2.val) = normalDiff l w := rfl

/-- The normal quotient map over the first chart. -/
theorem normalQuotientMap_north (z : ℂ) (v : Fin 3 → ℂ) :
    letI := twoChartAtlas.charts
    let l := Geometry.Toric.A2.projectiveSouth z
    let q : NormalFiber l := Submodule.Quotient.mk
      (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) chart₀ ![z,0,0] v)
    ((normalQuotientMap l q).1.val, (normalQuotientMap l q).2.val) =
      (v 1 • ![1,z], v 2 • ![1,z]) := by
  let _ := twoChartAtlas.charts
  obtain ⟨-, h2, -⟩ := normal_local_model chart₀ chart₀_localDiffeomorph projectiveSouth southChart
    (Or.inr rfl) southChart_source southChart_target southChart_symm_apply zeroSection_south
    fibreNorth contDiff_fibreNorth normalFibreMap_chart₀ (fun z => ![1, z]) fderiv_fibreNorth_zero z
  exact (normalQuotientMap_val _ _).trans (h2 v)

/-- The normal quotient map over the second chart. -/
theorem normalQuotientMap_south (w : ℂ) (v : Fin 3 → ℂ) :
    letI := twoChartAtlas.charts
    let l := Geometry.Toric.A2.projectiveNorth w
    let q : NormalFiber l := Submodule.Quotient.mk
      (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) chart₁ ![w,0,0] v)
    ((normalQuotientMap l q).1.val, (normalQuotientMap l q).2.val) =
      (v 1 • ![w,1], v 2 • ![w,1]) := by
  let _ := twoChartAtlas.charts
  obtain ⟨-, h2, -⟩ := normal_local_model chart₁ chart₁_localDiffeomorph projectiveNorth northChart
    (Or.inl rfl) northChart_source northChart_target northChart_symm_apply zeroSection_north
    fibreSouth contDiff_fibreSouth normalFibreMap_chart₁ (fun w => ![w, 1]) fderiv_fibreSouth_zero w
  exact (normalQuotientMap_val _ _).trans (h2 v)

end NormalQuotient

section ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]

/-- The tangent coordinate change is the derivative of the chart transition. -/
theorem tangentCoordChange_eq_fderiv (x m : M) :
    tangentCoordChange 𝓘(ℂ,E) m x m =
      fderiv ℂ (chartAt E x ∘ (chartAt E m).symm) (chartAt E m m) := by
  rw [tangentCoordChange_def]; simp [fderivWithin_univ]

/-- The differential of a holomorphic map into a vector space, computed in an arbitrary chart of
the source. -/
theorem mfderiv_in_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : M → F}
    {x m : M} (hm : m ∈ (chartAt E x).source) (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f m) (w : E) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f m w =
      fderiv ℂ (f ∘ (chartAt E x).symm) (chartAt E x m) (tangentCoordChange 𝓘(ℂ,E) m x m w) := by
  set φ := chartAt E x
  set χ := chartAt E m
  have hχm : m ∈ χ.source := mem_chart_source E m
  -- the representation of `f` in the chart `φ` is differentiable at `φ m`
  have hfφ : DifferentiableAt ℂ (f ∘ φ.symm) (φ m) := by
    have h1 : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 φ.symm (φ m) :=
      (contMDiffOn_chart_symm (x := x)).contMDiffAt (φ.open_target.mem_nhds (φ.map_source hm))
    have h2 : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f (φ.symm (φ m)) := by rw [φ.left_inv hm]; exact hf
    exact ((contMDiffAt_iff_contDiffAt.1 (h2.comp (φ m) h1)).differentiableAt one_ne_zero)
  -- the transition is differentiable at `χ m`
  have hT : HasFDerivAt (φ ∘ χ.symm) (tangentCoordChange 𝓘(ℂ,E) m x m) (χ m) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ,E)) (x := m) (y := x) (z := m)
      ⟨by simpa using hχm, by simpa using hm⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
      hasFDerivWithinAt_univ] at h
    exact h
  have hS : IsOpen (χ.target ∩ χ.symm ⁻¹' φ.source) :=
    χ.continuousOn_symm.isOpen_inter_preimage χ.open_target φ.open_source
  have hmS : χ m ∈ χ.target ∩ χ.symm ⁻¹' φ.source :=
    ⟨χ.map_source hχm, by rw [mem_preimage, χ.left_inv hχm]; exact hm⟩
  have hev : f ∘ χ.symm =ᶠ[𝓝 (χ m)] (f ∘ φ.symm) ∘ (φ ∘ χ.symm) := by
    filter_upwards [hS.mem_nhds hmS] with y hy
    simp only [comp_apply]
    rw [φ.left_inv hy.2]
  have hmf : mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f m = fderiv ℂ (f ∘ χ.symm) (χ m) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp [writtenInExtChartAt, range_id, fderivWithin_univ, Function.comp_def]
    rfl
  have hφχ : (φ ∘ χ.symm) (χ m) = φ m := by simp only [comp_apply]; rw [χ.left_inv hχm]
  have hfφ' : HasFDerivAt (f ∘ φ.symm) (fderiv ℂ (f ∘ φ.symm) (φ m)) ((φ ∘ χ.symm) (χ m)) := by
    rw [hφχ]; exact hfφ.hasFDerivAt
  have hcomp := hfφ'.comp (χ m) hT
  rw [hmf, hev.fderiv_eq, hcomp.fderiv]
  rfl

/-- The differential of a holomorphic map between complex manifolds, read in arbitrary charts of
the source and the target. -/
theorem mfderiv_in_charts {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ,E') 1 N]
    {g : N → M} {x : N} {y : M} {n : N} (hn : n ∈ (chartAt E' x).source)
    (hgn : g n ∈ (chartAt E y).source) (hg : ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E) 1 g n) (w : E') :
    tangentCoordChange 𝓘(ℂ,E) (g n) y (g n) (mfderiv 𝓘(ℂ,E') 𝓘(ℂ,E) g n w) =
      fderiv ℂ (chartAt E y ∘ g ∘ (chartAt E' x).symm) (chartAt E' x n)
        (tangentCoordChange 𝓘(ℂ,E') n x n w) := by
  set φ := chartAt E y
  set φ' := chartAt E (g n)
  set χ := chartAt E' x
  set χ' := chartAt E' n
  have hn' : n ∈ χ'.source := mem_chart_source E' n
  have hgn' : g n ∈ φ'.source := mem_chart_source E (g n)
  -- the map in the preferred charts and in the given charts
  have hgcont : ContinuousAt g n := hg.continuousAt
  have hrep : DifferentiableAt ℂ (φ ∘ g ∘ χ.symm) (χ n) := by
    have h1 : ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E') 1 χ.symm (χ n) :=
      (contMDiffOn_chart_symm (x := x)).contMDiffAt (χ.open_target.mem_nhds (χ.map_source hn))
    have h2 : ContMDiffAt 𝓘(ℂ,E') 𝓘(ℂ,E) 1 g (χ.symm (χ n)) := by rw [χ.left_inv hn]; exact hg
    have h3 : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 φ (g (χ.symm (χ n))) := by
      rw [χ.left_inv hn]
      exact (contMDiffOn_chart (x := y)).contMDiffAt (φ.open_source.mem_nhds hgn)
    exact ((contMDiffAt_iff_contDiffAt.1 (h3.comp (χ n) (h2.comp (χ n) h1))).differentiableAt
      one_ne_zero)
  have hT : HasFDerivAt (χ ∘ χ'.symm) (tangentCoordChange 𝓘(ℂ,E') n x n) (χ' n) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ,E')) (x := n) (y := x) (z := n)
      ⟨by simpa using hn', by simpa using hn⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
      hasFDerivWithinAt_univ] at h
    exact h
  have hT' : HasFDerivAt (φ ∘ φ'.symm) (tangentCoordChange 𝓘(ℂ,E) (g n) y (g n)) (φ' (g n)) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ,E)) (x := g n) (y := y) (z := g n)
      ⟨by simpa using hgn', by simpa using hgn⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
      hasFDerivWithinAt_univ] at h
    exact h
  have hmf : HasFDerivAt (φ' ∘ g ∘ χ'.symm) (mfderiv 𝓘(ℂ,E') 𝓘(ℂ,E) g n) (χ' n) := by
    have hd := (hg.mdifferentiableAt one_ne_zero)
    rw [hd.mfderiv]
    have := hd.differentiableWithinAt_writtenInExtChartAt
    simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
      differentiableWithinAt_univ, fderivWithin_univ] at this ⊢
    exact this.hasFDerivAt
  -- both sides are derivatives of the same germ at `χ' n`
  have hS : ∀ᶠ z in 𝓝 (χ' n), χ'.symm z ∈ χ.source ∧ g (χ'.symm z) ∈ φ.source ∧
      g (χ'.symm z) ∈ φ'.source ∧ z ∈ χ'.target := by
    have hc : ContinuousAt (g ∘ χ'.symm) (χ' n) := by
      refine ContinuousAt.comp (g := g) ?_ ((χ'.continuousAt_symm (χ'.map_source hn')))
      rw [χ'.left_inv hn']; exact hgcont
    have h1 : ∀ᶠ z in 𝓝 (χ' n), χ'.symm z ∈ χ.source :=
      (χ'.continuousAt_symm (χ'.map_source hn')).preimage_mem_nhds
        (by rw [χ'.left_inv hn']; exact χ.open_source.mem_nhds hn)
    have h2 : ∀ᶠ z in 𝓝 (χ' n), (g ∘ χ'.symm) z ∈ φ.source :=
      hc.preimage_mem_nhds (by simp only [comp_apply]; rw [χ'.left_inv hn']
                               exact φ.open_source.mem_nhds hgn)
    have h3 : ∀ᶠ z in 𝓝 (χ' n), (g ∘ χ'.symm) z ∈ φ'.source :=
      hc.preimage_mem_nhds (by simp only [comp_apply]; rw [χ'.left_inv hn']
                               exact φ'.open_source.mem_nhds hgn')
    filter_upwards [h1, h2, h3, χ'.open_target.mem_nhds (χ'.map_source hn')] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  -- the left side
  have hL : HasFDerivAt (φ ∘ g ∘ χ'.symm)
      ((tangentCoordChange 𝓘(ℂ,E) (g n) y (g n)).comp (mfderiv 𝓘(ℂ,E') 𝓘(ℂ,E) g n)) (χ' n) := by
    have hT'' : HasFDerivAt (φ ∘ φ'.symm) (tangentCoordChange 𝓘(ℂ,E) (g n) y (g n))
        ((φ' ∘ g ∘ χ'.symm) (χ' n)) := by
      simp only [comp_apply]; rw [χ'.left_inv hn']; exact hT'
    refine (hT''.comp (χ' n) hmf).congr_of_eventuallyEq ?_
    filter_upwards [hS] with z hz
    simp only [comp_apply]
    rw [φ'.left_inv hz.2.2.1]
  -- the right side
  have hR : HasFDerivAt (φ ∘ g ∘ χ'.symm)
      ((fderiv ℂ (φ ∘ g ∘ χ.symm) (χ n)).comp (tangentCoordChange 𝓘(ℂ,E') n x n)) (χ' n) := by
    have hrep' : HasFDerivAt (φ ∘ g ∘ χ.symm) (fderiv ℂ (φ ∘ g ∘ χ.symm) (χ n))
        ((χ ∘ χ'.symm) (χ' n)) := by
      simp only [comp_apply]; rw [χ'.left_inv hn']; exact hrep.hasFDerivAt
    refine (hrep'.comp (χ' n) hT).congr_of_eventuallyEq ?_
    filter_upwards [hS] with z hz
    simp only [comp_apply]
    rw [χ.left_inv hz.1]
  have h12 : ((tangentCoordChange 𝓘(ℂ,E) (g n) y (g n)).comp (mfderiv 𝓘(ℂ,E') 𝓘(ℂ,E) g n) :
      E' →L[ℂ] E) = (fderiv ℂ (φ ∘ g ∘ χ.symm) (χ n)).comp (tangentCoordChange 𝓘(ℂ,E') n x n) :=
    HasFDerivAt.unique (𝕜 := ℂ) hL hR
  exact DFunLike.congr_fun h12 w

end ChartCalculus

section SectionNormal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

/-- The normal fibre of a curve `s : ℙ¹ → M` at `l`. -/
abbrev SectionNormalFiber (a : Atlas E M) (s : Line → M) (l : Line) :=
  letI := a.charts
  E ⧸ LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l).toLinearMap
/-- The total space of the normal bundle of a curve. -/
abbrev SectionNormalTotal (a : Atlas E M) (s : Line → M) := Σ l : Line, SectionNormalFiber a s l
/-- The pulled-back tangent bundle of a curve, inside `ℙ¹ × TM`. -/
abbrev SectionTangentTotal (a : Atlas E M) (s : Line → M) :=
  letI := a.charts
  {p : Line × TangentBundle 𝓘(ℂ,E) M // p.2.proj = s p.1}
/-- The topology of the pulled-back tangent bundle. -/
abbrev sectionTangentTopology (a : Atlas E M) (s : Line → M) : TopologicalSpace (SectionTangentTotal a s) :=
  letI := a.charts
  letI := a.manifold
  inferInstance
attribute [instance] sectionTangentTopology
/-- The projection of tangent vectors to normal classes. -/
def normalProjection (a : Atlas E M) (s : Line → M) (p : SectionTangentTotal a s) : SectionNormalTotal a s :=
  ⟨p.val.1,Submodule.Quotient.mk p.val.2.snd⟩
/-- The quotient topology of the normal bundle. -/
def sectionNormalTopology (a : Atlas E M) (s : Line → M) : TopologicalSpace (SectionNormalTotal a s) :=
  TopologicalSpace.coinduced (normalProjection a s) (sectionTangentTopology a s)
attribute [instance] sectionNormalTopology

theorem sectionNormal_isOpen_iff (a : Atlas E M) (s : Line → M) (U : Set (SectionNormalTotal a s)) :
    IsOpen U ↔ IsOpen (normalProjection a s ⁻¹' U) := Iff.rfl

theorem normalProjection_surjective (a : Atlas E M) (s : Line → M) :
    Surjective (normalProjection a s) := by
  rintro ⟨l, q⟩
  induction q using Submodule.Quotient.induction_on with | H w =>
  let _ := a.charts
  exact ⟨⟨(l, ⟨s l, w⟩), rfl⟩, rfl⟩

theorem normalProjection_isQuotientMap (a : Atlas E M) (s : Line → M) :
    IsQuotientMap (normalProjection a s) :=
  ⟨⟨rfl⟩, normalProjection_surjective a s⟩

theorem continuous_normalProjection (a : Atlas E M) (s : Line → M) :
    Continuous (normalProjection a s) :=
  continuous_coinduced_rng

end SectionNormal

section Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In a three-dimensional space every nonzero vector is the first vector of a linear coordinate
system. -/
theorem exists_coordinates_first (hd : Module.finrank ℂ E = 3) {v : E} (hv : v ≠ 0) :
    ∃ Λ : E ≃L[ℂ] (Fin 3 → ℂ), Λ v = Pi.single 0 1 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨μ₀, hμ₀⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  set μ : E →L[ℂ] ℂ := (μ₀ v)⁻¹ • μ₀
  have hμ : μ v = 1 := by simp [μ, inv_mul_cancel₀ hμ₀]
  set C := LinearMap.ker (μ : E →ₗ[ℂ] ℂ)
  have hC : Module.finrank ℂ C = Module.finrank ℂ (Fin 2 → ℂ) := by
    have hr : LinearMap.range (μ : E →ₗ[ℂ] ℂ) = ⊤ := by
      rw [LinearMap.range_eq_top]; intro c; exact ⟨c • v, by simp [hμ]⟩
    have h := LinearMap.finrank_range_add_finrank_ker (μ : E →ₗ[ℂ] ℂ)
    rw [hr, finrank_top, Module.finrank_self, hd] at h
    rw [Module.finrank_fin_fun]
    show Module.finrank ℂ (LinearMap.ker (μ : E →ₗ[ℂ] ℂ)) = 2
    omega
  set eC : C ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofFinrankEq _ _ hC
  set P : E →ₗ[ℂ] C := LinearMap.codRestrict C
    ((LinearMap.id) - (μ : E →ₗ[ℂ] ℂ).smulRight v) (fun w => by simp [C, hμ])
  have hP : ∀ w, (P w : E) = w - μ w • v := fun w => rfl
  set L : E →ₗ[ℂ] (Fin 3 → ℂ) := (LinearMap.pi fun i : Fin 3 =>
    Fin.cases (μ : E →ₗ[ℂ] ℂ) (fun j => (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
      ((eC : C →ₗ[ℂ] (Fin 2 → ℂ)).comp P)) i)
  have hL : ∀ w, L w = Fin.cons (μ w) (eC (P w)) := by
    intro w; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hLi : Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [hL] at hw
    have h0 : μ w = 0 := by simpa using congrFun hw 0
    have h1 : eC (P w) = 0 := by
      funext j; simpa using congrFun hw j.succ
    have h2 : P w = 0 := by simpa using h1
    have h3 : w - μ w • v = 0 := by
      rw [← hP, h2]; rfl
    rw [h0, zero_smul, sub_zero] at h3
    exact h3
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Fin 3 → ℂ) := by
    rw [hd, Module.finrank_fin_fun]
  refine ⟨(LinearMap.linearEquivOfInjective L hLi hdim).toContinuousLinearEquiv, ?_⟩
  show L v = _
  rw [hL, hμ]
  have : P v = 0 := Subtype.ext (by rw [hP, hμ, one_smul, sub_self]; rfl)
  rw [this, map_zero]
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

end Coordinates

section Curve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
  (s : Line → M)

/-- A curve `s : ℙ¹ → M` read in the charts at `l₀` and `s l₀`. -/
def curveRep (l₀ : Line) (z : ℂ) : E := chartAt E (s l₀) (s ((chartAt ℂ l₀).symm z))

/-- The domain of the chart representation of the curve. -/
def curveDomain (l₀ : Line) : Set ℂ :=
  (chartAt ℂ l₀).target ∩ (chartAt ℂ l₀).symm ⁻¹' (s ⁻¹' (chartAt E (s l₀)).source)

/-- The tangent vector of the chart representation. -/
def curveDir (l₀ : Line) (z : ℂ) : E := deriv (curveRep s l₀) z

variable {s}

theorem curveDomain_isOpen (hs : Continuous s) (l₀ : Line) : IsOpen (curveDomain (E := E) s l₀) :=
  (chartAt ℂ l₀).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ l₀).open_target
    ((chartAt E (s l₀)).open_source.preimage hs)

theorem mem_curveDomain {l₀ l : Line} (hl : l ∈ (chartAt ℂ l₀).source)
    (hsl : s l ∈ (chartAt E (s l₀)).source) : chartAt ℂ l₀ l ∈ curveDomain (E := E) s l₀ :=
  ⟨(chartAt ℂ l₀).map_source hl, by
    rw [mem_preimage, mem_preimage, (chartAt ℂ l₀).left_inv hl]; exact hsl⟩

theorem curveRep_contDiffOn (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (l₀ : Line) :
    ContDiffOn ℂ ⊤ (curveRep (E := E) s l₀) (curveDomain (E := E) s l₀) := by
  have h := ((contMDiffOn_iff (I := 𝓘(ℂ,ℂ)) (I' := 𝓘(ℂ,E))).1 (hs.contMDiffOn (s := univ))).2
    l₀ (s l₀)
  simp only [extChartAt_coe, extChartAt_coe_symm, extChartAt_target, extChartAt_source,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ,
    univ_inter, Function.comp_id, Function.id_comp] at h
  have hd : DifferentiableOn ℂ (curveRep (E := E) s l₀) (curveDomain (E := E) s l₀) :=
    (h.differentiableOn one_ne_zero).mono fun z hz => hz
  exact hd.contDiffOn (curveDomain_isOpen hs.continuous l₀)

theorem curveDir_contDiffOn (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (l₀ : Line) :
    ContDiffOn ℂ ⊤ (curveDir (E := E) s l₀) (curveDomain (E := E) s l₀) := by
  have h := (curveRep_contDiffOn hs l₀).fderiv_of_isOpen (curveDomain_isOpen hs.continuous l₀)
    (m := ⊤) le_top
  have h2 := h.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  exact h2.congr fun z _ => (fderiv_apply_one_eq_deriv).symm

/-- The differential of the curve, with plain types. -/
def curveDiff (s : Line → M) (l : Line) : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l

/-- The coordinate change of the line, with plain types. -/
def lineTcc (l l₀ : Line) : ℂ →L[ℂ] ℂ := tangentCoordChange 𝓘(ℂ,ℂ) l l₀ l

/-- The coordinate change of `M` along the curve, with plain types. -/
def curveTcc (s : Line → M) (l l₀ : Line) : E →L[ℂ] E := tangentCoordChange 𝓘(ℂ,E) (s l) (s l₀) (s l)

/-- The inverse coordinate change of `M` along the curve, with plain types. -/
def curveTccInv (s : Line → M) (l l₀ : Line) : E →L[ℂ] E :=
  tangentCoordChange 𝓘(ℂ,E) (s l₀) (s l) (s l)

theorem curveTcc_inv {l₀ l : Line} (hsl : s l ∈ (chartAt E (s l₀)).source) (w : E) :
    curveTccInv s l l₀ (curveTcc s l l₀ w) = w := by
  unfold curveTccInv curveTcc
  rw [tangentCoordChange_comp (I := 𝓘(ℂ,E))]
  · exact tangentCoordChange_self (by simpa using mem_chart_source E (s l))
  · exact ⟨⟨by simpa using mem_chart_source E (s l), by simpa using hsl⟩,
      by simpa using mem_chart_source E (s l)⟩

theorem curveTcc_inv' {l₀ l : Line} (hsl : s l ∈ (chartAt E (s l₀)).source) (w : E) :
    curveTcc s l l₀ (curveTccInv s l l₀ w) = w := by
  unfold curveTccInv curveTcc
  rw [tangentCoordChange_comp (I := 𝓘(ℂ,E))]
  · exact tangentCoordChange_self (by simpa using hsl)
  · exact ⟨⟨by simpa using hsl, by simpa using mem_chart_source E (s l)⟩, by simpa using hsl⟩

theorem lineTcc_inv {l₀ l : Line} (hl : l ∈ (chartAt ℂ l₀).source) (t : ℂ) :
    tangentCoordChange 𝓘(ℂ,ℂ) l₀ l l (lineTcc l l₀ t) = t := by
  unfold lineTcc
  rw [tangentCoordChange_comp (I := 𝓘(ℂ,ℂ))]
  · exact tangentCoordChange_self (by simpa using mem_chart_source ℂ l)
  · exact ⟨⟨by simpa using mem_chart_source ℂ l, by simpa using hl⟩, by simpa using mem_chart_source ℂ l⟩

theorem lineTcc_inv' {l₀ l : Line} (hl : l ∈ (chartAt ℂ l₀).source) (t : ℂ) :
    lineTcc l l₀ (tangentCoordChange 𝓘(ℂ,ℂ) l₀ l l t) = t := by
  unfold lineTcc
  rw [tangentCoordChange_comp (I := 𝓘(ℂ,ℂ))]
  · exact tangentCoordChange_self (by simpa using hl)
  · exact ⟨⟨by simpa using hl, by simpa using mem_chart_source ℂ l⟩, by simpa using hl⟩

/-- **The tangent line of the curve in coordinates.** In the fibre coordinates at `s l₀`, the
image of the differential of `s` at `l` is spanned by the tangent vector of the chart
representation, by the invertible coordinate change of the line. -/
theorem curve_tangent_in_chart (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) {l₀ l : Line}
    (hl : l ∈ (chartAt ℂ l₀).source) (hsl : s l ∈ (chartAt E (s l₀)).source) (t : ℂ) :
    curveTcc s l l₀ (curveDiff s l t) = (lineTcc l l₀ t) • curveDir (E := E) s l₀ (chartAt ℂ l₀ l) := by
  have h := mfderiv_in_charts (x := l₀) (y := s l₀) hl hsl (hs l) t
  exact h.trans (fderiv_eq_smul_deriv _)

theorem curveDir_ne_zero (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) {l₀ l : Line}
    (hl : l ∈ (chartAt ℂ l₀).source) (hsl : s l ∈ (chartAt E (s l₀)).source)
    (hi : Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l)) : curveDir (E := E) s l₀ (chartAt ℂ l₀ l) ≠ 0 := by
  intro h0
  set t := tangentCoordChange 𝓘(ℂ,ℂ) l₀ l l (1 : ℂ)
  have h1 := curve_tangent_in_chart hs hl hsl t
  rw [lineTcc_inv' hl, h0, smul_zero] at h1
  have h2 : curveDiff (E := E) s l t = 0 := by
    have h3 := congrArg (curveTccInv s l l₀) h1
    rw [curveTcc_inv hsl, map_zero] at h3
    exact h3
  have h4 : t = 0 := hi (h2.trans (map_zero (curveDiff s l)).symm)
  have h5 := congrArg (lineTcc l l₀) h4
  rw [lineTcc_inv' hl, map_zero] at h5
  exact one_ne_zero h5

end Curve

section NormalChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]

/-- The complex structure of `M` as atlas data. -/
abbrev ambientAtlas : Atlas E M := ⟨inferInstance, inferInstance⟩

variable {s : Line → M}

/-- The projection of `ℂ³` onto the plane `u₀ = 0` along the vector `ρ` (with `ρ₀ ≠ 0`). -/
def planeProjection (ρ : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun u := ![u 1 - (ρ 1 / ρ 0) * u 0, u 2 - (ρ 2 / ρ 0) * u 0]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by funext i; fin_cases i <;> simp <;> ring

theorem planeProjection_self (ρ : Fin 3 → ℂ) (hρ : ρ 0 ≠ 0) : planeProjection ρ ρ = 0 := by
  funext i; fin_cases i <;> simp [planeProjection] <;> field_simp <;> ring

theorem planeProjection_cons (ρ : Fin 3 → ℂ) (y : Fin 2 → ℂ) :
    planeProjection ρ (Fin.cons 0 y) = y := by
  funext i; fin_cases i <;> simp [planeProjection] <;> rfl

theorem planeProjection_decomp (ρ : Fin 3 → ℂ) (hρ : ρ 0 ≠ 0) (u : Fin 3 → ℂ) :
    (Fin.cons 0 (planeProjection ρ u) : Fin 3 → ℂ) = u - (u 0 / ρ 0) • ρ := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp; field_simp; ring
  · fin_cases j <;> simp [planeProjection] <;> field_simp <;> ring

variable (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (hd : Module.finrank ℂ E = 3)
  (hi : ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l))

/-- Linear coordinates of `E` at `l₀` in which the tangent vector of the curve is the first
coordinate vector. -/
def normalFrame (l₀ : Line) : E ≃L[ℂ] (Fin 3 → ℂ) :=
  Classical.choose (exists_coordinates_first hd
    (curveDir_ne_zero hs (mem_chart_source ℂ l₀) (mem_chart_source E (s l₀)) (hi l₀)))

theorem normalFrame_spec (l₀ : Line) :
    normalFrame hs hd hi l₀ (curveDir (E := E) s l₀ (chartAt ℂ l₀ l₀)) = Pi.single 0 1 :=
  Classical.choose_spec (exists_coordinates_first hd
    (curveDir_ne_zero hs (mem_chart_source ℂ l₀) (mem_chart_source E (s l₀)) (hi l₀)))

/-- The tangent vector of the curve in the frame at `l₀`. -/
def normalRho (l₀ : Line) (z : ℂ) : Fin 3 → ℂ := normalFrame hs hd hi l₀ (curveDir (E := E) s l₀ z)

/-- The domain of the normal chart at `l₀`. -/
def normalDomain (l₀ : Line) : Set Line :=
  {l | l ∈ (chartAt ℂ l₀).source ∧ s l ∈ (chartAt E (s l₀)).source ∧
    normalRho hs hd hi l₀ (chartAt ℂ l₀ l) 0 ≠ 0}

theorem mem_normalDomain_self (l₀ : Line) : l₀ ∈ normalDomain hs hd hi l₀ := by
  refine ⟨mem_chart_source ℂ l₀, mem_chart_source E (s l₀), ?_⟩
  rw [normalRho, normalFrame_spec]
  simp

/-- The fibre coordinates of the normal chart at `l₀`, on the tangent space at `s l`. -/
def normalFibreLin (l₀ l : Line) : E →ₗ[ℂ] (Fin 2 → ℂ) :=
  (planeProjection (normalRho hs hd hi l₀ (chartAt ℂ l₀ l))).comp
    ((normalFrame hs hd hi l₀ : E →ₗ[ℂ] (Fin 3 → ℂ)).comp (curveTcc (E := E) s l l₀ : E →ₗ[ℂ] E))

theorem normalFibreLin_apply (l₀ l : Line) (w : E) :
    normalFibreLin hs hd hi l₀ l w = planeProjection (normalRho hs hd hi l₀ (chartAt ℂ l₀ l))
      (normalFrame hs hd hi l₀ (curveTcc s l l₀ w)) := rfl

theorem normalFibreLin_tangent {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) (t : ℂ) :
    normalFibreLin hs hd hi l₀ l (curveDiff (E := E) s l t) = 0 := by
  rw [normalFibreLin_apply, curve_tangent_in_chart hs hl.1 hl.2.1, map_smul]
  show planeProjection _ (_ • normalRho hs hd hi l₀ (chartAt ℂ l₀ l)) = 0
  rw [map_smul, planeProjection_self _ hl.2.2, smul_zero]

theorem curveTccInv_dir_mem {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) :
    ∃ t : ℂ, curveDiff (E := E) s l t = curveTccInv s l l₀ (curveDir (E := E) s l₀ (chartAt ℂ l₀ l)) := by
  refine ⟨tangentCoordChange 𝓘(ℂ,ℂ) l₀ l l (1 : ℂ), ?_⟩
  have h := curve_tangent_in_chart hs hl.1 hl.2.1 (tangentCoordChange 𝓘(ℂ,ℂ) l₀ l l (1 : ℂ))
  rw [lineTcc_inv' hl.1, one_smul] at h
  rw [← h, curveTcc_inv hl.2.1]

theorem normalRho_continuousOn (l₀ : Line) :
    ContinuousOn (fun l => normalRho hs hd hi l₀ (chartAt ℂ l₀ l))
      ((chartAt ℂ l₀).source ∩ s ⁻¹' (chartAt E (s l₀)).source) := by
  have h1 := (curveDir_contDiffOn hs l₀).continuousOn
  have h2 : ContinuousOn (fun l => curveDir (E := E) s l₀ (chartAt ℂ l₀ l))
      ((chartAt ℂ l₀).source ∩ s ⁻¹' (chartAt E (s l₀)).source) :=
    h1.comp ((chartAt ℂ l₀).continuousOn.mono inter_subset_left)
      (fun l hl => mem_curveDomain hl.1 hl.2)
  exact (normalFrame hs hd hi l₀).continuous.comp_continuousOn h2

theorem normalDomain_isOpen (l₀ : Line) : IsOpen (normalDomain hs hd hi l₀) := by
  have hU : IsOpen ((chartAt ℂ l₀).source ∩ s ⁻¹' (chartAt E (s l₀)).source) :=
    (chartAt ℂ l₀).open_source.inter ((chartAt E (s l₀)).open_source.preimage hs.continuous)
  have hc : ContinuousOn (fun l => normalRho hs hd hi l₀ (chartAt ℂ l₀ l) 0)
      ((chartAt ℂ l₀).source ∩ s ⁻¹' (chartAt E (s l₀)).source) :=
    (continuous_apply 0).comp_continuousOn (normalRho_continuousOn hs hd hi l₀)
  have := hc.isOpen_inter_preimage hU (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
  convert this using 1
  ext l
  simp only [normalDomain, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
    mem_singleton_iff]
  tauto

theorem normalFibreLin_range {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) :
    LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l).toLinearMap ≤
      LinearMap.ker (normalFibreLin hs hd hi l₀ l) := by
  rintro w ⟨t, rfl⟩
  exact normalFibreLin_tangent hs hd hi hl t

/-- The fibre coordinates of the normal chart, extended by zero outside its domain. -/
def normalFibreLin' (l₀ l : Line) : E →ₗ[ℂ] (Fin 2 → ℂ) := by
  classical
  exact if l ∈ normalDomain hs hd hi l₀ then normalFibreLin hs hd hi l₀ l else 0

theorem normalFibreLin'_eq {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) (w : E) :
    normalFibreLin' hs hd hi l₀ l w = normalFibreLin hs hd hi l₀ l w := by
  unfold normalFibreLin'
  rw [if_pos hl]

theorem normalFibreLin'_range (l₀ l : Line) :
    LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l).toLinearMap ≤
      LinearMap.ker (normalFibreLin' hs hd hi l₀ l) := by
  classical
  by_cases hl : l ∈ normalDomain hs hd hi l₀
  · intro w hw
    exact (normalFibreLin'_eq hs hd hi hl w).trans (normalFibreLin_range hs hd hi hl hw)
  · intro w _
    unfold normalFibreLin'
    rw [if_neg hl]; rfl

/-- The fibre coordinates of the normal chart on the normal fibre at `l`. -/
def normalFibreBar (l₀ l : Line) :
    SectionNormalFiber (ambientAtlas (E := E) (M := M)) s l →ₗ[ℂ] (Fin 2 → ℂ) := by
  exact Submodule.liftQ _ (normalFibreLin' hs hd hi l₀ l) (normalFibreLin'_range hs hd hi l₀ l)

theorem normalFibreBar_mk {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) (w : E) :
    normalFibreBar hs hd hi l₀ l (Submodule.Quotient.mk w) = normalFibreLin hs hd hi l₀ l w :=
  normalFibreLin'_eq hs hd hi hl w

theorem normalChart_source_isOpen (l₀ : Line) :
    IsOpen (Sigma.fst ⁻¹' normalDomain hs hd hi l₀ :
      Set (SectionNormalTotal (ambientAtlas (E := E) (M := M)) s)) :=
  (sectionNormal_isOpen_iff _ s _).2
    ((normalDomain_isOpen hs hd hi l₀).preimage (continuous_fst.comp continuous_subtype_val))

theorem sigma_mk_eq {β : Line → Type*} (f : ∀ m, β m) {l m : Line} (h : m = l) {q : β l}
    (hq : f l = q) : (⟨m, f m⟩ : Σ l, β l) = ⟨l, q⟩ := by
  subst h; rw [hq]

/-- **The normal chart at `l₀`**: the base coordinate and the two fibre coordinates. -/
def normalChart (l₀ : Line) :
    OpenPartialHomeomorph (SectionNormalTotal (ambientAtlas (E := E) (M := M)) s) (Fin 3 → ℂ) where
  toFun p := Fin.cons (chartAt ℂ l₀ p.1) (normalFibreBar hs hd hi l₀ p.1 p.2)
  invFun y := ⟨(chartAt ℂ l₀).symm (y 0), Submodule.Quotient.mk
    (curveTccInv s ((chartAt ℂ l₀).symm (y 0)) l₀
      ((normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y))))⟩
  source := Sigma.fst ⁻¹' normalDomain hs hd hi l₀
  target := {y | y 0 ∈ (chartAt ℂ l₀).target ∧ (chartAt ℂ l₀).symm (y 0) ∈ normalDomain hs hd hi l₀}
  map_source' := by
    rintro ⟨l, q⟩ hl
    refine ⟨(chartAt ℂ l₀).map_source hl.1, ?_⟩
    simp only [Fin.cons_zero]
    rw [(chartAt ℂ l₀).left_inv hl.1]
    exact hl
  map_target' := by
    intro y hy
    exact hy.2
  left_inv' := by
    rintro ⟨l, q⟩ hl
    simp only [Fin.cons_zero, Fin.tail_cons]
    refine sigma_mk_eq (β := fun l => SectionNormalFiber (ambientAtlas (E := E) (M := M)) s l)
      (fun m => Submodule.Quotient.mk (curveTccInv s m l₀
        ((normalFrame hs hd hi l₀).symm (Fin.cons 0 (normalFibreBar hs hd hi l₀ l q)))))
      ((chartAt ℂ l₀).left_inv hl.1) ?_
    induction q using Submodule.Quotient.induction_on with | H w =>
    rw [normalFibreBar_mk hs hd hi hl, normalFibreLin_apply, planeProjection_decomp _ hl.2.2]
    set u := normalFrame hs hd hi l₀ (curveTcc s l l₀ w)
    set ρ := normalRho hs hd hi l₀ (chartAt ℂ l₀ l)
    have hρ : (normalFrame hs hd hi l₀).symm ρ = curveDir (E := E) s l₀ (chartAt ℂ l₀ l) := by
      simp [ρ, normalRho]
    have hval : curveTccInv s l l₀ ((normalFrame hs hd hi l₀).symm (u - (u 0 / ρ 0) • ρ)) =
        w - (u 0 / ρ 0) • curveTccInv s l l₀ (curveDir (E := E) s l₀ (chartAt ℂ l₀ l)) := by
      rw [map_sub, map_smul, hρ, ContinuousLinearEquiv.symm_apply_apply, map_sub, map_smul,
        curveTcc_inv hl.2.1]
    rw [hval]
    obtain ⟨t, ht⟩ := curveTccInv_dir_mem hs hd hi hl
    rw [← ht]
    refine (Submodule.Quotient.eq _).2 ⟨-(u 0 / ρ 0) • t, ?_⟩
    show curveDiff (E := E) s l (-(u 0 / ρ 0) • t) = _
    rw [map_smul]
    abel_nf
    simp only [smul_assoc]
  right_inv' := by
    intro y hy
    simp only
    set m := (chartAt ℂ l₀).symm (y 0)
    rw [normalFibreBar_mk hs hd hi hy.2, normalFibreLin_apply, curveTcc_inv' hy.2.2.1,
      ContinuousLinearEquiv.apply_symm_apply, planeProjection_cons,
      (chartAt ℂ l₀).right_inv hy.1, Fin.cons_self_tail]
  open_source := normalChart_source_isOpen hs hd hi l₀
  open_target := by
    have h := (chartAt ℂ l₀).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ l₀).open_target
      (normalDomain_isOpen hs hd hi l₀)
    exact h.preimage (continuous_apply (A := fun _ : Fin 3 => ℂ) 0)
  continuousOn_toFun := by
    rw [(normalProjection_isQuotientMap _ s).continuousOn_isOpen_iff
      (normalChart_source_isOpen hs hd hi l₀)]
    set ψ := chartAt ℂ l₀
    set triv := trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀)
    set S : Set (SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) :=
      normalProjection _ s ⁻¹' (Sigma.fst ⁻¹' normalDomain hs hd hi l₀)
    have hfst : Continuous (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        p.val.1) := continuous_fst.comp continuous_subtype_val
    have hψ : ContinuousOn (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        ψ p.val.1) S := ψ.continuousOn.comp hfst.continuousOn fun p hp => hp.1
    have hρ : ContinuousOn (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        normalRho hs hd hi l₀ (ψ p.val.1)) S :=
      (normalRho_continuousOn hs hd hi l₀).comp hfst.continuousOn fun p hp => ⟨hp.1, hp.2.1⟩
    have htr : ContinuousOn (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        (triv p.val.2).2) S := by
      refine continuous_snd.comp_continuousOn (triv.continuousOn.comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun p hp => ?_)
      show p.val.2.proj ∈ triv.baseSet
      rw [p.property]
      exact hp.2.1
    have hu : ContinuousOn (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        normalFrame hs hd hi l₀ (triv p.val.2).2) S :=
      (normalFrame hs hd hi l₀).continuous.comp_continuousOn htr
    have hρ0 : ∀ p ∈ S, normalRho hs hd hi l₀ (ψ p.val.1) 0 ≠ 0 := fun p hp => hp.2.2
    refine ContinuousOn.congr (f := fun p => Fin.cons (ψ p.val.1)
      (planeProjection (normalRho hs hd hi l₀ (ψ p.val.1))
        (normalFrame hs hd hi l₀ (triv p.val.2).2))) ?_ ?_
    · refine continuousOn_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hψ
      · have hc : ∀ k : Fin 3, ContinuousOn (fun p : SectionTangentTotal
            (ambientAtlas (E := E) (M := M)) s => normalFrame hs hd hi l₀ (triv p.val.2).2 k) S :=
          fun k => (continuous_apply k).comp_continuousOn hu
        have hr : ∀ k : Fin 3, ContinuousOn (fun p : SectionTangentTotal
            (ambientAtlas (E := E) (M := M)) s => normalRho hs hd hi l₀ (ψ p.val.1) k) S :=
          fun k => (continuous_apply k).comp_continuousOn hρ
        fin_cases j
        · simp only [Fin.cons_succ, planeProjection, LinearMap.coe_mk, AddHom.coe_mk]
          exact (hc 1).sub (((hr 1).div (hr 0) hρ0).mul (hc 0))
        · simp only [Fin.cons_succ, planeProjection, LinearMap.coe_mk, AddHom.coe_mk]
          exact (hc 2).sub (((hr 2).div (hr 0) hρ0).mul (hc 0))
    · rintro ⟨⟨l, ⟨b, v⟩⟩, hb⟩ hp
      simp only at hb
      subst hb
      exact congrArg (Fin.cons (α := fun _ : Fin 3 => ℂ) (ψ l)) (normalFibreBar_mk hs hd hi hp v)
  continuousOn_invFun := by
    set ψ := chartAt ℂ l₀
    set triv := trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀)
    have hcons : Continuous (fun y : Fin 3 → ℂ => (Fin.cons 0 (Fin.tail y) : Fin 3 → ℂ)) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_const
      · simpa [Fin.tail] using continuous_apply j.succ
    have hm : ContinuousOn (fun y : Fin 3 → ℂ => ψ.symm (y 0))
        {y | y 0 ∈ ψ.target ∧ ψ.symm (y 0) ∈ normalDomain hs hd hi l₀} :=
      ψ.continuousOn_symm.comp (continuous_apply 0).continuousOn fun y hy => hy.1
    have hw : Continuous (fun y : Fin 3 → ℂ =>
        (normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y))) :=
      (normalFrame hs hd hi l₀).symm.continuous.comp hcons
    have hpair : ContinuousOn (fun y : Fin 3 → ℂ =>
        (ψ.symm (y 0), triv.toOpenPartialHomeomorph.symm
          (s (ψ.symm (y 0)), (normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y)))))
        {y | y 0 ∈ ψ.target ∧ ψ.symm (y 0) ∈ normalDomain hs hd hi l₀} := by
      refine hm.prodMk (triv.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((hs.continuous.comp_continuousOn hm).prodMk hw.continuousOn) fun y hy => ?_)
      show (s (ψ.symm (y 0)), _) ∈ triv.target
      rw [triv.target_eq]
      exact ⟨hy.2.2.1, mem_univ _⟩
    have hsub : ContinuousOn (fun y : Fin 3 → ℂ =>
        (⟨(ψ.symm (y 0), triv.toOpenPartialHomeomorph.symm
          (s (ψ.symm (y 0)), (normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y)))), rfl⟩ :
          SectionTangentTotal (ambientAtlas (E := E) (M := M)) s))
        {y | y 0 ∈ ψ.target ∧ ψ.symm (y 0) ∈ normalDomain hs hd hi l₀} :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.2 hpair
    exact (continuous_normalProjection _ s).comp_continuousOn hsub

end NormalChart

section Transitions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]

omit [FiniteDimensional ℂ E] in
/-- The chart transitions of a complex manifold modelled on a vector space are holomorphic. -/
theorem chart_transition_contDiffOn (x x' : M) :
    ContDiffOn ℂ 1 (chartAt E x ∘ (chartAt E x').symm) ((chartAt E x').symm ≫ₕ chartAt E x).source := by
  have h := contDiffOn_ext_coord_change (I := 𝓘(ℂ,E)) (n := 1) x x'
  simpa [extChartAt_coe, extChartAt_coe_symm, OpenPartialHomeomorph.trans_source,
    PartialEquiv.trans_source, extChartAt_target, Function.comp_def] using h

/-- The derivative of a chart transition is holomorphic. -/
theorem fderiv_chart_transition_contDiffOn (x x' : M) :
    ContDiffOn ℂ ∞ (fderiv ℂ (chartAt E x ∘ (chartAt E x').symm))
      ((chartAt E x').symm ≫ₕ chartAt E x).source :=
  (ComplexManifold.contDiffOn_infty_of_one ((chartAt E x').symm ≫ₕ chartAt E x).open_source
    (chart_transition_contDiffOn x x')).fderiv_of_isOpen
    ((chartAt E x').symm ≫ₕ chartAt E x).open_source (le_of_eq (by simp))

omit [FiniteDimensional ℂ E] in
theorem tangentCoordChange_eq_fderiv_transition {x x' m : M} :
    tangentCoordChange 𝓘(ℂ,E) x' x m =
      fderiv ℂ (chartAt E x ∘ (chartAt E x').symm) (chartAt E x' m) := by
  rw [tangentCoordChange_def]; simp [fderivWithin_univ]

end Transitions

theorem contDiffOn_fin_cons {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {S : Set X}
    {f : X → ℂ} {g : X → Fin 2 → ℂ} (hf : ContDiffOn ℂ 1 f S) (hg : ContDiffOn ℂ 1 g S) :
    ContDiffOn ℂ 1 (fun x => (Fin.cons (f x) (g x) : Fin 3 → ℂ)) S := by
  refine contDiffOn_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using (contDiffOn_pi.1 hg) j

theorem planeProjection_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {S : Set X}
    {ρ u : X → Fin 3 → ℂ} (hρ : ContDiffOn ℂ 1 ρ S) (hu : ContDiffOn ℂ 1 u S)
    (h0 : ∀ x ∈ S, ρ x 0 ≠ 0) :
    ContDiffOn ℂ 1 (fun x => planeProjection (ρ x) (u x)) S := by
  have hρi : ∀ k, ContDiffOn ℂ 1 (fun x => ρ x k) S := fun k => (contDiffOn_pi.1 hρ) k
  have hui : ∀ k, ContDiffOn ℂ 1 (fun x => u x k) S := fun k => (contDiffOn_pi.1 hu) k
  refine contDiffOn_pi.2 fun j => ?_
  fin_cases j
  · simp only [planeProjection, LinearMap.coe_mk, AddHom.coe_mk]
    exact (hui 1).sub (((hρi 1).div (hρi 0) h0).mul (hui 0))
  · simp only [planeProjection, LinearMap.coe_mk, AddHom.coe_mk]
    exact (hui 2).sub (((hρi 2).div (hρi 0) h0).mul (hui 0))

section NormalTransition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
  {s : Line → M} (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (hd : Module.finrank ℂ E = 3)
  (hi : ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l))

theorem normalRho_contDiffOn (l₀ : Line) :
    ContDiffOn ℂ 1 (normalRho hs hd hi l₀) (curveDomain (E := E) s l₀) :=
  (normalFrame hs hd hi l₀).contDiff.comp_contDiffOn
    ((curveDir_contDiffOn hs l₀).of_le le_top)

/-- The transitions between normal charts are holomorphic. -/
theorem normalChart_transitions (l₀ l₁ : Line) :
    ContDiffOn ℂ 1 ((normalChart hs hd hi l₀).symm.trans (normalChart hs hd hi l₁))
      ((normalChart hs hd hi l₀).symm.trans (normalChart hs hd hi l₁)).source := by
  set ψ₀ := chartAt ℂ l₀
  set ψ₁ := chartAt ℂ l₁
  set S := ((normalChart hs hd hi l₀).symm.trans (normalChart hs hd hi l₁)).source
  have hS : ∀ y ∈ S, y 0 ∈ ψ₀.target ∧ ψ₀.symm (y 0) ∈ normalDomain hs hd hi l₀ ∧
      ψ₀.symm (y 0) ∈ normalDomain hs hd hi l₁ := by
    intro y hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  have hL : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ => ψ₁ (ψ₀.symm (y 0))) S :=
    (chart_transition_contDiffOn l₁ l₀).comp (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn
      fun y hy => ⟨(hS y hy).1, (hS y hy).2.2.1⟩
  have hR : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ => normalRho hs hd hi l₁ (ψ₁ (ψ₀.symm (y 0)))) S :=
    (normalRho_contDiffOn hs hd hi l₁).comp hL fun y hy =>
      mem_curveDomain (hS y hy).2.2.1 (hS y hy).2.2.2.1
  have hA : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ =>
      fderiv ℂ (chartAt E (s l₁) ∘ (chartAt E (s l₀)).symm) (curveRep (E := E) s l₀ (y 0))) S := by
    refine ((fderiv_chart_transition_contDiffOn (s l₁) (s l₀)).of_le (by exact_mod_cast le_top)).comp
      (((curveRep_contDiffOn hs l₀).of_le le_top).comp (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn
        fun y hy => ?_) fun y hy => ?_
    · have := mem_curveDomain (E := E) (s := s) (hS y hy).2.1.1 (hS y hy).2.1.2.1
      rwa [ψ₀.right_inv (hS y hy).1] at this
    · have hm := hS y hy
      refine ⟨(chartAt E (s l₀)).map_source hm.2.1.2.1, ?_⟩
      show (chartAt E (s l₀)).symm (chartAt E (s l₀) (s (ψ₀.symm (y 0)))) ∈ (chartAt E (s l₁)).source
      rw [(chartAt E (s l₀)).left_inv hm.2.1.2.1]
      exact hm.2.2.2.1
  have hw : ContDiff ℂ 1 (fun y : Fin 3 → ℂ =>
      (normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y))) := by
    refine (normalFrame hs hd hi l₀).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using contDiff_const
    · simpa [Fin.tail] using contDiff_apply ℂ ℂ j.succ
  have hu : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ => normalFrame hs hd hi l₁
      (fderiv ℂ (chartAt E (s l₁) ∘ (chartAt E (s l₀)).symm) (curveRep (E := E) s l₀ (y 0))
        ((normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y))))) S :=
    (normalFrame hs hd hi l₁).contDiff.comp_contDiffOn (hA.clm_apply hw.contDiffOn)
  refine (contDiffOn_fin_cons hL (planeProjection_contDiffOn hR hu fun y hy => ?_)).congr
    fun y hy => ?_
  · exact (hS y hy).2.2.2.2
  · obtain ⟨hy0, hm₀, hm₁⟩ := hS y hy
    set m := ψ₀.symm (y 0)
    set w := (normalFrame hs hd hi l₀).symm (Fin.cons 0 (Fin.tail y))
    have hcomp : curveTcc s m l₁ (curveTccInv s m l₀ w) =
        fderiv ℂ (chartAt E (s l₁) ∘ (chartAt E (s l₀)).symm) (curveRep (E := E) s l₀ (y 0)) w := by
      unfold curveTcc curveTccInv
      rw [tangentCoordChange_comp (I := 𝓘(ℂ,E)), tangentCoordChange_eq_fderiv_transition]
      · rfl
      · exact ⟨⟨by simpa using hm₀.2.1, by simpa using mem_chart_source E (s m)⟩,
          by simpa using hm₁.2.1⟩
    have h1 := normalFibreBar_mk hs hd hi hm₁ (curveTccInv s m l₀ w)
    rw [normalFibreLin_apply, hcomp] at h1
    exact congrArg (Fin.cons (α := fun _ : Fin 3 => ℂ) (ψ₁ m)) h1


/-- The complex structure of the normal bundle of a curve, by the normal charts. -/
def sectionNormalAtlasGen :
    Atlas (Fin 3 → ℂ) (SectionNormalTotal (ambientAtlas (E := E) (M := M)) s) :=
  ⟨ComplexManifold.coverAtlas (normalChart hs hd hi)
      (fun p => ⟨p.1, mem_normalDomain_self hs hd hi p.1⟩),
    ComplexManifold.coverAtlas_isManifold _ _ (normalChart_transitions hs hd hi)⟩

end NormalTransition

/-- **The holomorphic normal bundle** of a holomorphic curve with injective differential in a
complex threefold. -/
def sectionNormalAtlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] (a : Atlas E M) (hd : Module.finrank ℂ E = 3) (s : Line → M)
    (hs : Hol (inferInstance : ChartedSpace ℂ Line) a.charts s)
    (hi : letI := a.charts; ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l)) :
    Atlas (Fin 3 → ℂ) (SectionNormalTotal a s) := by
  let _ := a.charts
  have _ := a.manifold
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  exact sectionNormalAtlasGen hs hd hi

theorem sumNorthChart_apply (p : TautologicalSum) :
    sumNorthChart p = ![Geometry.Toric.A2.southChart p.val.1, p.val.2.1 0, p.val.2.2 0] := rfl

theorem sumSouthChart_apply (p : TautologicalSum) :
    sumSouthChart p = ![Geometry.Toric.A2.northChart p.val.1, p.val.2.1 1, p.val.2.2 1] := rfl

section NormalIso

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
  {s : Line → M} (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (hd : Module.finrank ℂ E = 3)
  (hi : ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l))

/-- A holomorphic map into a vector space, read in a chart, has holomorphic differential. -/
theorem fderiv_chartRep_contDiffOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : M → F} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f U) (x : M) :
    ContDiffOn ℂ ∞ (fderiv ℂ (f ∘ (chartAt E x).symm))
      ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U) := by
  have hV : IsOpen ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U) :=
    (chartAt E x).continuousOn_symm.isOpen_inter_preimage (chartAt E x).open_target hU
  have h1 : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (f ∘ (chartAt E x).symm)
      ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U) :=
    hf.comp ((contMDiffOn_chart_symm (x := x)).mono inter_subset_left) fun y hy => hy.2
  have h2 : ContDiffOn ℂ 1 (f ∘ (chartAt E x).symm)
      ((chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U) := contMDiffOn_iff_contDiffOn.1 h1
  exact (ComplexManifold.contDiffOn_infty_of_one hV h2).fderiv_of_isOpen hV (le_of_eq (by simp))


variable {Fmap : M → (Fin 2 → ℂ) × (Fin 2 → ℂ)} {U : Set M}
  (hU : IsOpen U) (hsU : ∀ l, s l ∈ U)
  (hF : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 1 Fmap U)
  (Φ : ∀ l, SectionNormalFiber (ambientAtlas (E := E) (M := M)) s l →ₗ[ℂ]
    (Fin 2 → ℂ) × (Fin 2 → ℂ))
  (hΦ : ∀ l (w : E), Φ l (Submodule.Quotient.mk w) =
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) Fmap (s l) w)
  (hmem : ∀ l q, (Φ l q).1 ∈ l.submodule ∧ (Φ l q).2 ∈ l.submodule)

/-- The fibrewise map of the normal bundle to `O(-1) ⊕ O(-1)`. -/
def normalTotalMap (Φ : ∀ l, SectionNormalFiber (ambientAtlas (E := E) (M := M)) s l →ₗ[ℂ]
    (Fin 2 → ℂ) × (Fin 2 → ℂ))
    (hmem : ∀ l q, (Φ l q).1 ∈ l.submodule ∧ (Φ l q).2 ∈ l.submodule)
    (p : SectionNormalTotal (ambientAtlas (E := E) (M := M)) s) : TautologicalSum :=
  ⟨(p.1, Φ p.1 p.2), hmem p.1 p.2⟩

/-- The base chart of the line underlying a chart of `O(-1) ⊕ O(-1)`. -/
def sumBaseChart : Bool → OpenPartialHomeomorph Line ℂ
  | true => Geometry.Toric.A2.southChart
  | false => Geometry.Toric.A2.northChart

/-- The fibre index read by a chart of `O(-1) ⊕ O(-1)`. -/
def sumFibreIndex : Bool → Fin 2
  | true => 0
  | false => 1

theorem sumChartFamily_apply (i : Bool) (q : TautologicalSum) :
    sumChartFamily i q = ![sumBaseChart i q.val.1, q.val.2.1 (sumFibreIndex i),
      q.val.2.2 (sumFibreIndex i)] := by
  cases i <;> rfl

theorem sumChartFamily_source (i : Bool) :
    (sumChartFamily i).source = {q | q.val.1 ∈ (sumBaseChart i).source} := by
  cases i
  · show {q : TautologicalSum | q.val.1 ∈ range Geometry.Toric.A2.projectiveNorth} = _
    rw [← Geometry.Toric.A2.northChart_source]; rfl
  · show {q : TautologicalSum | q.val.1 ∈ range Geometry.Toric.A2.projectiveSouth} = _
    rw [← Geometry.Toric.A2.southChart_source]; rfl

theorem sumChartFamily_target (i : Bool) : (sumChartFamily i).target = univ := by
  cases i <;> rfl

theorem sumBaseChart_mem (i : Bool) : sumBaseChart i ∈ atlas ℂ Line := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

include hU hsU hF hΦ in
/-- The fibrewise map is holomorphic over the intersection of a normal chart with a chart of
`O(-1) ⊕ O(-1)`. -/
theorem normalTotalMap_contMDiffOn (l : Line) (i : Bool) :
    letI := (sectionNormalAtlasGen hs hd hi).charts
    letI := tautologicalSumAtlas.charts
    ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (normalTotalMap Φ hmem)
      ((normalChart hs hd hi l).source ∩ Sigma.fst ⁻¹' (sumBaseChart i).source) := by
  let _ := (sectionNormalAtlasGen hs hd hi).charts
  have _ := (sectionNormalAtlasGen hs hd hi).manifold
  let _ := tautologicalSumAtlas.charts
  have _ := tautologicalSumAtlas.manifold
  set N := normalChart hs hd hi l
  set c := sumChartFamily i
  set ψ := chartAt ℂ l
  set φ := chartAt E (s l)
  set O := N.source ∩ Sigma.fst ⁻¹' (sumBaseChart i).source
  set e₀ := normalTotalMap Φ hmem
  have hN : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 N N.source :=
    contMDiffOn_of_mem_maximalAtlas
      ((contDiffGroupoid 1 𝓘(ℂ, Fin 3 → ℂ)).subset_maximalAtlas ⟨l, rfl⟩)
  have hc : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 c.symm c.target :=
    (coverAtlas_chart_holomorphic sumChartFamily sum_covered sum_transitions i).2
  set T := N.target ∩ N.symm ⁻¹' O
  -- the coordinate representation
  set G := fderiv ℂ (Fmap ∘ φ.symm)
  set w : (Fin 3 → ℂ) → E := fun y => (normalFrame hs hd hi l).symm (Fin.cons 0 (Fin.tail y))
  set R : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y =>
    ![sumBaseChart i (ψ.symm (y 0)), (G (curveRep (E := E) s l (y 0)) (w y)).1 (sumFibreIndex i),
      (G (curveRep (E := E) s l (y 0)) (w y)).2 (sumFibreIndex i)]
  have hT : ∀ y ∈ T, y 0 ∈ ψ.target ∧ ψ.symm (y 0) ∈ normalDomain hs hd hi l ∧
      ψ.symm (y 0) ∈ (sumBaseChart i).source := fun y hy => ⟨hy.1.1, hy.1.2, hy.2.2⟩
  have hReq : EqOn (c ∘ e₀ ∘ N.symm) R T := by
    intro y hy
    obtain ⟨hy0, hm, hmc⟩ := hT y hy
    set m := ψ.symm (y 0)
    have hFm : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 1 Fmap (s m) :=
      hF.contMDiffAt (hU.mem_nhds (hsU m))
    have hval : Φ m (Submodule.Quotient.mk (curveTccInv s m l (w y))) =
        G (curveRep (E := E) s l (y 0)) (w y) := by
      rw [hΦ, mfderiv_in_chart hm.2.1 hFm]
      show G (φ (s m)) (curveTcc s m l (curveTccInv s m l (w y))) = _
      rw [curveTcc_inv' hm.2.1]
      rfl
    show sumChartFamily i (e₀ (N.symm y)) = R y
    rw [sumChartFamily_apply]
    show ![sumBaseChart i m, (Φ m (Submodule.Quotient.mk (curveTccInv s m l (w y)))).1
      (sumFibreIndex i), (Φ m (Submodule.Quotient.mk (curveTccInv s m l (w y)))).2
      (sumFibreIndex i)] = R y
    rw [hval]
  have hRc : ContDiffOn ℂ 1 R T := by
    have hB : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ => sumBaseChart i (ψ.symm (y 0))) T := by
      have h1 : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (sumBaseChart i) (sumBaseChart i).source :=
        contMDiffOn_of_mem_maximalAtlas
          ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas (sumBaseChart_mem i))
      have h2 : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 ψ.symm ψ.target := contMDiffOn_chart_symm
      have h3 : ContDiffOn ℂ 1 (sumBaseChart i ∘ ψ.symm)
          (ψ.target ∩ ψ.symm ⁻¹' (sumBaseChart i).source) :=
        contMDiffOn_iff_contDiffOn.1 (h1.comp (h2.mono inter_subset_left) fun z hz => hz.2)
      exact h3.comp (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn fun y hy =>
        ⟨(hT y hy).1, (hT y hy).2.2⟩
    have hG : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ => G (curveRep (E := E) s l (y 0))) T := by
      refine ((fderiv_chartRep_contDiffOn hU hF (s l)).of_le (by exact_mod_cast le_top)).comp
        (((curveRep_contDiffOn hs l).of_le le_top).comp
          (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn fun y hy => ?_) fun y hy => ?_
      · obtain ⟨hy0, hm, -⟩ := hT y hy
        have := mem_curveDomain (E := E) (s := s) hm.1 hm.2.1
        rwa [ψ.right_inv hy0] at this
      · obtain ⟨hy0, hm, -⟩ := hT y hy
        refine ⟨φ.map_source hm.2.1, ?_⟩
        show φ.symm (φ (s (ψ.symm (y 0)))) ∈ U
        rw [φ.left_inv hm.2.1]
        exact hsU _
    have hw : ContDiff ℂ 1 w := by
      refine (normalFrame hs hd hi l).symm.contDiff.comp ?_
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using contDiff_const
      · simpa [Fin.tail] using contDiff_apply ℂ ℂ j.succ
    have happ : ContDiffOn ℂ 1 (fun y => G (curveRep (E := E) s l (y 0)) (w y)) T :=
      hG.clm_apply hw.contDiffOn
    have h1 : ContDiffOn ℂ 1 (fun y => (G (curveRep (E := E) s l (y 0)) (w y)).1 (sumFibreIndex i)) T :=
      (contDiff_apply ℂ ℂ (sumFibreIndex i)).comp_contDiffOn (contDiffOn_fst.comp happ (mapsTo_univ _ _))
    have h2 : ContDiffOn ℂ 1 (fun y => (G (curveRep (E := E) s l (y 0)) (w y)).2 (sumFibreIndex i)) T :=
      (contDiff_apply ℂ ℂ (sumFibreIndex i)).comp_contDiffOn (contDiffOn_snd.comp happ (mapsTo_univ _ _))
    refine contDiffOn_pi.2 fun j => ?_
    fin_cases j
    · simpa [R] using hB
    · simpa [R] using h1
    · simpa [R] using h2
  have hO : EqOn e₀ (c.symm ∘ R ∘ N) O := by
    intro x hx
    have hNx : N.symm (N x) = x := N.left_inv hx.1
    have hcx : e₀ x ∈ c.source := by
      rw [sumChartFamily_source]; exact hx.2
    show e₀ x = c.symm (R (N x))
    rw [← hReq ⟨N.map_source hx.1, by rw [mem_preimage, hNx]; exact hx⟩]
    show e₀ x = c.symm (c (e₀ (N.symm (N x))))
    rw [hNx, c.left_inv hcx]
  refine ContMDiffOn.congr ?_ hO
  refine hc.comp ((hRc.contMDiffOn).comp (hN.mono inter_subset_left) fun x hx =>
    ⟨N.map_source hx.1, by rw [mem_preimage, N.left_inv hx.1]; exact hx⟩) fun x _ => ?_
  rw [sumChartFamily_target]; exact mem_univ _

include hU hsU hF hΦ in
theorem normalTotalMap_holomorphic :
    letI := (sectionNormalAtlasGen hs hd hi).charts
    letI := tautologicalSumAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (normalTotalMap Φ hmem) := by
  let _ := (sectionNormalAtlasGen hs hd hi).charts
  let _ := tautologicalSumAtlas.charts
  intro p
  have hi' : ∃ i, p.1 ∈ (sumBaseChart i).source := by
    rcases Geometry.Toric.A2.mem_range_projectiveNorth_or_south p.1 with h | h
    · exact ⟨false, by rw [sumBaseChart, Geometry.Toric.A2.northChart_source]; exact h⟩
    · exact ⟨true, by rw [sumBaseChart, Geometry.Toric.A2.southChart_source]; exact h⟩
  obtain ⟨i, hpi⟩ := hi'
  have hO : IsOpen ((normalChart hs hd hi p.1).source ∩ Sigma.fst ⁻¹' (sumBaseChart i).source) :=
    (normalChart hs hd hi p.1).open_source.inter ((sectionNormal_isOpen_iff _ s _).2
      ((sumBaseChart i).open_source.preimage (continuous_fst.comp continuous_subtype_val)))
  exact (normalTotalMap_contMDiffOn hs hd hi hU hsU hF Φ hΦ hmem p.1 i).contMDiffAt
    (hO.mem_nhds ⟨mem_normalDomain_self hs hd hi p.1, hpi⟩)

theorem normalTotalMap_bijective
    (hinj : ∀ l, Injective (Φ l))
    (hsurj : ∀ l a b, a ∈ l.submodule → b ∈ l.submodule → ∃ q, Φ l q = (a, b)) :
    Bijective (normalTotalMap Φ hmem) := by
  constructor
  · rintro ⟨l, q⟩ ⟨l', q'⟩ h
    have h1 : l = l' := congrArg (fun p => p.val.1) h
    subst h1
    have h2 : Φ l q = Φ l q' := congrArg (fun p => p.val.2) h
    rw [hinj l h2]
  · rintro ⟨⟨l, a, b⟩, ha, hb⟩
    obtain ⟨q, hq⟩ := hsurj l a b ha hb
    exact ⟨⟨l, q⟩, Subtype.ext (by simp [normalTotalMap, hq])⟩

include hU hsU hF hΦ in
/-- **The normal bundle is `O(-1) ⊕ O(-1)`**: a fibrewise isomorphism of the normal bundle of the
curve onto `O(-1) ⊕ O(-1)`, given by the differential of a holomorphic map along the curve, is a
biholomorphism. -/
theorem normalBundle_biholomorphic
    (hinj : ∀ l, Injective (Φ l))
    (hsurj : ∀ l a b, a ∈ l.submodule → b ∈ l.submodule → ∃ q, Φ l q = (a, b)) :
    ∃ e : SectionNormalTotal (ambientAtlas (E := E) (M := M)) s ≃ₜ TautologicalSum,
      Bihol (sectionNormalAtlasGen hs hd hi).charts tautologicalSumAtlas.charts e ∧
      ∀ p, e p = normalTotalMap Φ hmem p := by
  let _ := (sectionNormalAtlasGen hs hd hi).charts
  have _ := (sectionNormalAtlasGen hs hd hi).manifold
  let _ := tautologicalSumAtlas.charts
  have _ := tautologicalSumAtlas.manifold
  have hhol := normalTotalMap_holomorphic hs hd hi hU hsU hF Φ hΦ hmem
  have hbij := normalTotalMap_bijective Φ hmem hinj hsurj
  have hloc : IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (normalTotalMap Φ hmem) :=
    isLocalDiffeomorph_of_bijective_mfderiv _ hhol
      (bijective_mfderiv_of_injective rfl _ hhol hbij.1)
  set D := hloc.diffeomorphOfBijective hbij
  exact ⟨D.toHomeomorph, ⟨D.contMDiff, D.symm.contMDiff⟩, fun p => rfl⟩

end NormalIso

section OriginalNormal

/-- The base point of `O(-1) ⊕ O(-1)`. -/
def tautSumBase (q : TautologicalSum) : Line := q.val.1

theorem tautSumBase_holomorphic :
    Hol tautologicalSumAtlas.charts (inferInstance : ChartedSpace ℂ Line) tautSumBase := by
  let _ := tautologicalSumAtlas.charts
  intro q
  obtain ⟨i, hi⟩ := sum_covered q
  have h1 := (coverAtlas_chart_holomorphic sumChartFamily sum_covered sum_transitions i).1
  have h2 : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (sumBaseChart i).symm (sumBaseChart i).target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      ((contDiffGroupoid 1 𝓘(ℂ,ℂ)).subset_maximalAtlas (sumBaseChart_mem i))
  have h3 : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ,ℂ) 1
      (fun q => (sumBaseChart i).symm (sumChartFamily i q 0)) (sumChartFamily i).source := by
    refine h2.comp (((contDiff_apply ℂ ℂ (0 : Fin 3)).contMDiff.comp_contMDiffOn h1)) fun q hq => ?_
    rw [sumChartFamily_source] at hq
    show sumChartFamily i q 0 ∈ (sumBaseChart i).target
    rw [sumChartFamily_apply]
    exact (sumBaseChart i).map_source hq
  refine (h3.contMDiffAt ((sumChartFamily i).open_source.mem_nhds hi)).congr_of_eventuallyEq ?_
  filter_upwards [(sumChartFamily i).open_source.mem_nhds hi] with q' hq'
  rw [sumChartFamily_source] at hq'
  show q'.val.1 = (sumBaseChart i).symm (sumChartFamily i q' 0)
  rw [sumChartFamily_apply]
  exact ((sumBaseChart i).left_inv hq').symm

/-- The base point of the two-chart carrier. -/
def lineBase (z : TwoChartSpace) : Line := tautSumBase (twoChartTotalSpace z)

theorem lineBase_holomorphic :
    Hol twoChartAtlas.charts (inferInstance : ChartedSpace ℂ Line) lineBase :=
  hol_comp _ _ _ twoChartTotalSpace_spec.1.1 tautSumBase_holomorphic

theorem lineBase_zeroSection (l : Line) : lineBase (zeroSection l) = l := by
  simp [lineBase, zeroSection, tautSumBase]

theorem zeroSection_mfderiv_injective :
    letI := twoChartAtlas.charts
    ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l) := by
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  intro l t t' h
  have h1 : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l :=
    (zeroSection_spec.2.1 l).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,ℂ) lineBase (zeroSection l) :=
    (lineBase_holomorphic (zeroSection l)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp l h2 h1
  have hid : lineBase ∘ zeroSection = id := funext lineBase_zeroSection
  rw [hid, mfderiv_id] at hcomp
  have e1 := DFunLike.congr_fun hcomp t
  have e2 := DFunLike.congr_fun hcomp t'
  have := congrArg (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,ℂ) lineBase (zeroSection l)) h
  exact e1.trans (this.trans e2.symm)

/-- The holomorphic structure of the normal bundle of the zero section. -/
def originalNormalAtlas : Atlas (Fin 3 → ℂ) (SectionNormalTotal twoChartAtlas zeroSection) :=
  sectionNormalAtlas twoChartAtlas (Module.finrank_fin_fun ℂ) zeroSection zeroSection_spec.2.1
    zeroSection_mfderiv_injective

/-- The fibrewise normal map of the zero section into `O(-1) ⊕ O(-1)`. -/
def originalNormalTotalMap (p : SectionNormalTotal twoChartAtlas zeroSection) : TautologicalSum :=
  ⟨(p.1,(normalQuotientMap p.1 p.2).1.val,(normalQuotientMap p.1 p.2).2.val),
    (normalQuotientMap p.1 p.2).1.2, (normalQuotientMap p.1 p.2).2.2⟩

/-- The normal quotient maps as linear maps into `ℂ² × ℂ²`. -/
def normalQuotientVec (l : Line) : NormalFiber l →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  ((LineFiber l).subtype.prodMap (LineFiber l).subtype).comp
    (normalQuotientMap l : NormalFiber l →ₗ[ℂ] (LineFiber l × LineFiber l))

theorem originalNormal_exists :
    ∃ e : SectionNormalTotal twoChartAtlas zeroSection ≃ₜ TautologicalSum,
      Bihol originalNormalAtlas.charts tautologicalSumAtlas.charts e ∧
      ∀ p, e p = originalNormalTotalMap p := by
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  have hmem : ∀ l q, (normalQuotientVec l q).1 ∈ l.submodule ∧
      (normalQuotientVec l q).2 ∈ l.submodule := fun l q =>
    ⟨(normalQuotientMap l q).1.2, (normalQuotientMap l q).2.2⟩
  obtain ⟨e, he, hep⟩ := normalBundle_biholomorphic (E := Fin 3 → ℂ) (M := TwoChartSpace)
    (s := zeroSection) zeroSection_spec.2.1 (Module.finrank_fin_fun ℂ)
    zeroSection_mfderiv_injective (Fmap := normalFibreMap) (U := univ) isOpen_univ
    (fun _ => mem_univ _) (normalFibreMap_holomorphic.contMDiffOn) normalQuotientVec
    (fun l w => rfl) hmem
    (fun l q q' h => (normalQuotientMap l).injective (Prod.ext (Subtype.ext
      (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))
    (fun l a b ha hb => ⟨(normalQuotientMap l).symm (⟨a, ha⟩, ⟨b, hb⟩), by
      simp [normalQuotientVec]⟩)
  exact ⟨e, he, fun p => (hep p).trans rfl⟩

/-- **The normal bundle of the zero section is `O(-1) ⊕ O(-1)`**, biholomorphically, by the
normal quotient maps over each point. -/
def originalNormalIso : {e : SectionNormalTotal twoChartAtlas zeroSection ≃ₜ TautologicalSum //
    Bihol originalNormalAtlas.charts tautologicalSumAtlas.charts e ∧
    (∀ p, e p = originalNormalTotalMap p) ∧
    ∀ q, (e.symm q).1 = q.val.1} :=
  ⟨Classical.choose originalNormal_exists, (Classical.choose_spec originalNormal_exists).1,
    (Classical.choose_spec originalNormal_exists).2, fun q => by
      have h := (Classical.choose_spec originalNormal_exists).2
        ((Classical.choose originalNormal_exists).symm q)
      rw [Homeomorph.apply_symm_apply] at h
      exact (congrArg (fun p => p.val.1) h).symm⟩

end OriginalNormal

section Opens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]

/-- The inclusion of an open subset has identity differential. -/
theorem mfderiv_opens_val (Ω : TopologicalSpace.Opens X) (x : Ω) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (Subtype.val : Ω → X) x = ContinuousLinearMap.id ℂ E := by
  have hmd : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (Subtype.val : Ω → X) x :=
    (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
  rw [hmd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ, Function.comp_id, Function.id_comp]
  have hev : (chartAt E x.val ∘ Subtype.val ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id := by
    have h1 := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) Ω (x := x)
    have h2 : (chartAt E x.val).target ∈ 𝓝 (chartAt E x.val x.val) :=
      (chartAt E x.val).open_target.mem_nhds ((chartAt E x.val).map_source (mem_chart_source E _))
    have hxx : chartAt E x x = chartAt E x.val x.val := rfl
    rw [hxx]
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [comp_apply, id]
    rw [← show (chartAt E x.val).symm z = ((chartAt E x).symm z).val from hz1,
      (chartAt E x.val).right_inv hz2]
  rw [hev.fderiv_eq, fderiv_id]

end Opens

section Transported

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

/-- A curve obtained by transporting the zero section by a map defined near it. -/
def transportedSection (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M)
    (hz : range zeroSection ⊆ Ω) : Line → M := fun l => J ⟨zeroSection l,hz ⟨l,rfl⟩⟩

/-- The zero section as a map into an open neighbourhood. -/
def zeroSectionIn (Ω : TopologicalSpace.Opens TwoChartSpace) (hz : range zeroSection ⊆ Ω)
    (l : Line) : Ω := ⟨zeroSection l, hz ⟨l, rfl⟩⟩

theorem zeroSectionIn_holomorphic (Ω : TopologicalSpace.Opens TwoChartSpace)
    (hz : range zeroSection ⊆ Ω) :
    letI := (restrictComplexAtlas twoChartAtlas Ω).charts
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (zeroSectionIn Ω hz) := by
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  exact (ComplexManifold.holomorphic_into_open_iff Ω _).2 zeroSection_spec.2.1

theorem mfderiv_zeroSectionIn (Ω : TopologicalSpace.Opens TwoChartSpace)
    (hz : range zeroSection ⊆ Ω) (l : Line) (t : ℂ) :
    letI := (restrictComplexAtlas twoChartAtlas Ω).charts
    mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) (zeroSectionIn Ω hz) l t =
      (letI := twoChartAtlas.charts; mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t) := by
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  have h1 : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) (zeroSectionIn Ω hz) l :=
    (zeroSectionIn_holomorphic Ω hz l).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) (Subtype.val : Ω → TwoChartSpace)
      (zeroSectionIn Ω hz l) := (contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp l h2 h1
  have hz' : Subtype.val ∘ zeroSectionIn Ω hz = zeroSection := rfl
  rw [hz', mfderiv_opens_val] at hc
  exact (DFunLike.congr_fun hc t).symm

theorem transported_finrank (hd : Module.finrank ℂ E = 3) :
    Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ E := by
  rw [Module.finrank_fin_fun, hd]

/-- The differential of the transporting map along the zero section, as a linear isomorphism. -/
def transportedDiff (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) : (Fin 3 → ℂ) ≃L[ℂ] E :=
  letI := a.charts
  haveI := a.manifold
  letI := (restrictComplexAtlas twoChartAtlas Ω).charts
  haveI := (restrictComplexAtlas twoChartAtlas Ω).manifold
  haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  (LinearEquiv.ofBijective
    ((show (Fin 3 → ℂ) →L[ℂ] E from mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J (zeroSectionIn Ω hz l)) :
      (Fin 3 → ℂ) →ₗ[ℂ] E)
    (by exact bijective_mfderiv_of_injective (transported_finrank hd) J hhol hJ.injective _)
    ).toContinuousLinearEquiv

theorem transportedDiff_apply (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) (v : Fin 3 → ℂ) :
    transportedDiff a hd Ω J hJ hhol hz l v =
      (letI := a.charts; letI := (restrictComplexAtlas twoChartAtlas Ω).charts
       mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J (zeroSectionIn Ω hz l) v) := rfl

theorem transportedSection_holomorphic (a : Atlas E M)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) :
    Hol (inferInstance : ChartedSpace ℂ Line) a.charts (transportedSection Ω J hz) :=
  hol_comp _ _ _ (zeroSectionIn_holomorphic Ω hz) hhol

theorem transportedSection_mfderiv (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) (t : ℂ) :
    (letI := a.charts; mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (transportedSection Ω J hz) l t) =
      transportedDiff a hd Ω J hJ hhol hz l
        (letI := twoChartAtlas.charts; mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t) := by
  let _ := a.charts
  have _ := a.manifold
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  have h1 : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) (zeroSectionIn Ω hz) l :=
    (zeroSectionIn_holomorphic Ω hz l).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J (zeroSectionIn Ω hz l) :=
    (hhol _).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp l h2 h1
  have := DFunLike.congr_fun hc t
  have h3 := mfderiv_zeroSectionIn Ω hz l t
  have h4 := DFunLike.congr_arg (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J (zeroSectionIn Ω hz l)) h3
  exact this.trans (h4.trans (transportedDiff_apply a hd Ω J hJ hhol hz l _).symm)

theorem transportedDiff_symm_mfderiv (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) (t : ℂ) :
    (transportedDiff a hd Ω J hJ hhol hz l).symm
        (letI := a.charts; mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (transportedSection Ω J hz) l t) =
      (letI := twoChartAtlas.charts; mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l t) := by
  exact (ContinuousLinearEquiv.symm_apply_eq _).2 (transportedSection_mfderiv a hd Ω J hJ hhol hz l t)

theorem transportedSection_mfderiv_injective (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) :
    letI := a.charts
    ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (transportedSection Ω J hz) l) := by
  intro l t t' h
  have h1 := transportedSection_mfderiv a hd Ω J hJ hhol hz l t
  have h2 := transportedSection_mfderiv a hd Ω J hJ hhol hz l t'
  exact zeroSection_mfderiv_injective l
    ((transportedDiff a hd Ω J hJ hhol hz l).injective (h1.symm.trans (h.trans h2)))

/-- The normal fibres of the transported curve, identified with `L ⊕ L` through the inverse
differential of the transporting map and the normal quotient map of the zero section. -/
def transportedNormalMap (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) :
    SectionNormalFiber a (transportedSection Ω J hz) l ≃ₗ[ℂ] (LineFiber l × LineFiber l) := by
  let _ := a.charts
  let _ := twoChartAtlas.charts
  refine (Submodule.Quotient.equiv _ _ (transportedDiff a hd Ω J hJ hhol hz l).symm.toLinearEquiv
    ?_).trans (normalQuotientMap l)
  ext x
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    exact (transportedDiff_symm_mfderiv a hd Ω J hJ hhol hz l t).symm
  · rintro ⟨t, rfl⟩
    refine ⟨mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (transportedSection Ω J hz) l t, ⟨t, rfl⟩, ?_⟩
    exact transportedDiff_symm_mfderiv a hd Ω J hJ hhol hz l t

/-- The normal bundle atlas of the transported curve. -/
def transportedNormalAtlas (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) : Atlas (Fin 3 → ℂ) (SectionNormalTotal a (transportedSection Ω J hz)) :=
  sectionNormalAtlas a hd (transportedSection Ω J hz) (transportedSection_holomorphic a Ω J hhol hz)
    (transportedSection_mfderiv_injective a hd Ω J hJ hhol hz)

theorem transportedNormalMap_derivative (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) (v : Fin 3 → ℂ) :
    letI := (restrictComplexAtlas twoChartAtlas Ω).charts
    letI := a.charts
    transportedNormalMap a hd Ω J hJ hhol hz l
      (Submodule.Quotient.mk (mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J ⟨zeroSection l,hz ⟨l,rfl⟩⟩ v)) =
      normalQuotientMap l (Submodule.Quotient.mk v) := by
  have h := (transportedDiff a hd Ω J hJ hhol hz l).symm_apply_apply v
  exact congrArg (fun u => normalQuotientMap l (Submodule.Quotient.mk u)) h

theorem transported_isLocalDiffeomorph (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J) :
    letI := a.charts
    letI := (restrictComplexAtlas twoChartAtlas Ω).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) 1 J :=
  letI := a.charts
  haveI := a.manifold
  letI := (restrictComplexAtlas twoChartAtlas Ω).charts
  haveI := (restrictComplexAtlas twoChartAtlas Ω).manifold
  haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  isLocalDiffeomorph_of_bijective_mfderiv J hhol
    (bijective_mfderiv_of_injective (transported_finrank hd) J hhol hJ.injective)

open Classical in
/-- The fibre coordinates of `O(-1) ⊕ O(-1)` carried to the image of the transporting map. -/
noncomputable def transportedFibreMap (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M)
    (y : M) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  if h : y ∈ range J then normalFibreMap (Classical.choose h).val else 0

theorem transportedFibreMap_comp (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M)
    (hJ : Injective J) (x : Ω) : transportedFibreMap Ω J (J x) = normalFibreMap x.val := by
  have h : J x ∈ range J := ⟨x, rfl⟩
  rw [transportedFibreMap, dif_pos h, hJ (Classical.choose_spec h)]

theorem transportedFibreMap_contMDiffOn (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J) :
    letI := a.charts
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 1 (transportedFibreMap Ω J) (range J) := by
  letI := a.charts
  haveI := a.manifold
  letI := (restrictComplexAtlas twoChartAtlas Ω).charts
  haveI := (restrictComplexAtlas twoChartAtlas Ω).manifold
  letI := twoChartAtlas.charts
  haveI := twoChartAtlas.manifold
  have hloc := transported_isLocalDiffeomorph a hd Ω J hJ hhol
  rintro _ ⟨x, rfl⟩
  have hx := hloc x
  have hev : transportedFibreMap Ω J =ᶠ[𝓝 (J x)] (fun y => normalFibreMap (hx.localInverse y).val) := by
    filter_upwards [hx.localInverse_open_source.mem_nhds hx.localInverse_mem_source] with y hy
    calc transportedFibreMap Ω J y = transportedFibreMap Ω J (J (hx.localInverse y)) := by
          rw [hx.localInverse_right_inv hy]
      _ = _ := transportedFibreMap_comp Ω J hJ.injective _
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 1
      (fun y => normalFibreMap (hx.localInverse y).val) (J x) :=
    (normalFibreMap_holomorphic _).comp _
      (((contMDiff_subtype_val (n := 1)) _).comp _ hx.localInverse_contMDiffAt)
  exact (hc.congr_of_eventuallyEq hev).contMDiffWithinAt

theorem transportedFibreMap_mfderiv (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) (u : Fin 3 → ℂ) :
    (letI := a.charts
     mfderiv 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) (transportedFibreMap Ω J)
      (transportedSection Ω J hz l) (transportedDiff a hd Ω J hJ hhol hz l u)) =
      (letI := twoChartAtlas.charts
       mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap (zeroSection l) u) := by
  letI := a.charts
  haveI := a.manifold
  letI := twoChartAtlas.charts
  haveI := twoChartAtlas.manifold
  have hO : IsOpen (range J) := hJ.isOpenMap.isOpen_range
  have h1 : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) (transportedFibreMap Ω J)
      (J (zeroSectionIn Ω hz l)) :=
    ((transportedFibreMap_contMDiffOn a hd Ω J hJ hhol).contMDiffAt
      (hO.mem_nhds ⟨_, rfl⟩)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E) J (zeroSectionIn Ω hz l) :=
    (hhol _).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp (zeroSectionIn Ω hz l) h1 h2
  have hfun : transportedFibreMap Ω J ∘ J = normalFibreMap ∘ Subtype.val :=
    funext (transportedFibreMap_comp Ω J hJ.injective)
  rw [hfun] at hc
  have h3 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) normalFibreMap
      (zeroSection l) := (normalFibreMap_holomorphic _).mdifferentiableAt one_ne_zero
  have h4 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) (Subtype.val : Ω → TwoChartSpace)
      (zeroSectionIn Ω hz l) := (contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero
  have hc2 := mfderiv_comp (zeroSectionIn Ω hz l) h3 h4
  rw [mfderiv_opens_val] at hc2
  exact (DFunLike.congr_fun hc u).symm.trans (DFunLike.congr_fun hc2 u)

/-- The normal quotient map of the transported curve, with values in `ℂ² × ℂ²`. -/
def transportedNormalVec (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) (l : Line) :
    SectionNormalFiber a (transportedSection Ω J hz) l →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  ((LineFiber l).subtype.prodMap (LineFiber l).subtype).comp
    (transportedNormalMap a hd Ω J hJ hhol hz l :
      SectionNormalFiber a (transportedSection Ω J hz) l →ₗ[ℂ] (LineFiber l × LineFiber l))

theorem transportedNormal_exists (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) :
    ∃ e : SectionNormalTotal a (transportedSection Ω J hz) ≃ₜ TautologicalSum,
      Bihol (transportedNormalAtlas a hd Ω J hJ hhol hz).charts tautologicalSumAtlas.charts e ∧
      ∀ p, (e p).val = (p.1,(transportedNormalMap a hd Ω J hJ hhol hz p.1 p.2).1.val,
        (transportedNormalMap a hd Ω J hJ hhol hz p.1 p.2).2.val) := by
  letI := a.charts
  haveI := a.manifold
  haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have hmem : ∀ l q, (transportedNormalVec a hd Ω J hJ hhol hz l q).1 ∈ l.submodule ∧
      (transportedNormalVec a hd Ω J hJ hhol hz l q).2 ∈ l.submodule := fun l q =>
    ⟨(transportedNormalMap a hd Ω J hJ hhol hz l q).1.2,
      (transportedNormalMap a hd Ω J hJ hhol hz l q).2.2⟩
  have hΦ : ∀ l (w : E), transportedNormalVec a hd Ω J hJ hhol hz l (Submodule.Quotient.mk w) =
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) (transportedFibreMap Ω J)
        (transportedSection Ω J hz l) w := by
    intro l w
    have hw := (transportedDiff a hd Ω J hJ hhol hz l).apply_symm_apply w
    have h := transportedFibreMap_mfderiv a hd Ω J hJ hhol hz l
      ((transportedDiff a hd Ω J hJ hhol hz l).symm w)
    rw [hw] at h
    exact h.symm
  obtain ⟨e, he, hep⟩ := normalBundle_biholomorphic (E := E) (M := M)
    (s := transportedSection Ω J hz) (transportedSection_holomorphic a Ω J hhol hz) hd
    (transportedSection_mfderiv_injective a hd Ω J hJ hhol hz)
    (Fmap := transportedFibreMap Ω J) (U := range J) hJ.isOpenMap.isOpen_range
    (fun l => ⟨_, rfl⟩) (transportedFibreMap_contMDiffOn a hd Ω J hJ hhol)
    (transportedNormalVec a hd Ω J hJ hhol hz) hΦ hmem
    (fun l q q' h => (transportedNormalMap a hd Ω J hJ hhol hz l).injective (Prod.ext
      (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))))
    (fun l x y hx hy => ⟨(transportedNormalMap a hd Ω J hJ hhol hz l).symm (⟨x, hx⟩, ⟨y, hy⟩), by
      simp [transportedNormalVec]⟩)
  exact ⟨e, he, fun p => congrArg Subtype.val (hep p)⟩

/-- **The normal bundle of the transported curve is `O(-1) ⊕ O(-1)`**, biholomorphically, through
the inverse differential of the transporting map. -/
def transportedNormalIso (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (Ω : TopologicalSpace.Opens TwoChartSpace) (J : Ω → M) (hJ : IsOpenEmbedding J)
    (hhol : Hol (restrictComplexAtlas twoChartAtlas Ω).charts a.charts J)
    (hz : range zeroSection ⊆ Ω) :
    {e : SectionNormalTotal a (transportedSection Ω J hz) ≃ₜ TautologicalSum //
      Bihol (transportedNormalAtlas a hd Ω J hJ hhol hz).charts tautologicalSumAtlas.charts e ∧
      ∀ p, (e p).val = (p.1,(transportedNormalMap a hd Ω J hJ hhol hz p.1 p.2).1.val,
        (transportedNormalMap a hd Ω J hJ hhol hz p.1 p.2).2.val)} :=
  ⟨Classical.choose (transportedNormal_exists a hd Ω J hJ hhol hz),
    Classical.choose_spec (transportedNormal_exists a hd Ω J hJ hhol hz)⟩

end Transported

end ComplexGeometry.Conifold
