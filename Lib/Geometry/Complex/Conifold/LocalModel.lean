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
