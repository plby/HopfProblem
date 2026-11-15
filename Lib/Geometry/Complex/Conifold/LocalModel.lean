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
* The holomorphic pulled-back tangent bundle `s*TM` of a holomorphic curve `s : ℙ¹ → M`
  (`sectionTangentAtlas`, `sectionTangentAtlas_spec`), the holomorphic normal bundle `s*TM / Ts` of
  such a curve with injective differential in a complex threefold (`sectionNormalAtlas`), the
  normal projection as a holomorphic submersion (`normalProjection_submersion`), and normal bundle
  isomorphisms with `O(-1) ⊕ O(-1)` for the zero section (`originalNormalIso`) and for its image
  under a holomorphic open embedding (`transportedNormalIso`).
* Reduced complex spaces: the sheaf of locally extendible functions on a subset of a normed space
  or of a complex manifold, its local reduced stalks and evaluation of germs (`evaluatedSubset`,
  `manifoldSubset`), holomorphic maps and pullbacks, isomorphisms of evaluated spaces, smooth
  points and their tangent spaces (`smoothTangent`).
* The node `det A = 0` and the column incidence variety `{(A, L) | im A ⊆ L}`: its two charts, its
  identification with the two-chart threefold (`incidenceComparison`), the comparison of its
  manifold sheaf with its reduced sheaf (`columnSheafComparison`), and the holomorphic projection
  to the node (`columnProjectionHol`).
* The resolution of the node by the column incidence variety: the zero fibre is `ℙ¹`, the
  projection is surjective and proper, an isomorphism off the zero fibre
  (`puncturedColumnIso`), and the zero fibre has normal rank two (`columnComplexSmallness`).
* The node is the quadric cone `∑ yᵢ² = 0` (`quadraticReducedIso`); it is smooth of dimension three
  away from `0` and singular at `0` (`nodeSingularLocus`, `reducedOrdinaryNodeGerm`).
* The height `a d = b c` of the node, holomorphic on the reduced node, equal to `x₀ x₁ x₂` in both
  charts and to the toric height (`toricHeightSquare`).
* The row incidence variety (transposed resolution), its identification with `O(-1) ⊕ O(-1)`
  by the two rows, its zero fibre and its punctured isomorphism; projective three-space with its
  affine charts, the quadric `p₀ p₃ = p₁ p₂` and the Segre isomorphism `ℙ¹ × ℙ¹ ≅` quadric
  (`segreIso`), whose inverse reads off the column and row lines of a rank-one matrix.
* The flop: the punctured isomorphism between the two resolutions over the identity of the node,
  which has no continuous extension (`noContinuousFlopExtension`), and the based transposition.
* Rank-one Hermitian projectors: the projector of a line, the line of a projector, the smooth
  real structure of the projector space and its diffeomorphism with `ℙ¹` (`projectorDiffeomorph`),
  and the Hermitian incidence variety, diffeomorphic to the column resolution
  (`hermitianIncidenceDiffeomorph`).
* The link of the node: the unit matrices of the node, the quotient `(S³ × S³)/S¹` of pairs of
  unit vectors by the circle acting with opposite weights, its positive slices, the factorization
  `[s, l] ↦ s lᵀ` (`linkFactorization`), the quaternionic map `[s, l] ↦ (u i u⁻¹, u v)` onto
  `S² × S³` with its Hopf lifts (`quaternionLink`, `quaternionLinkInverse`), the diffeomorphism
  of the link with `S² × S³` (`linkSphereProduct`), and the link as a compact regular level of
  `‖A‖²` on the smooth part of the node (`link_regularLevel`).
* The Hermitian disc bundles of the two resolutions: the closed disc bundle as a smooth manifold
  with boundary built from half-space parametrizations (`closedDisc_structure`), its compactness,
  the boundary sphere bundle diffeomorphic to the link (`boundaryLink`), the radial collar
  (`radialCollar`), the isomorphism of reduced spaces over annuli (`annularProjectionIso`), and
  shrinking of neighbourhoods along proper maps (`properMetricShrinking`).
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

instance twoChartOverlap_nonempty : Nonempty TwoChartOverlap := ⟨⟨fun _ => 1, one_ne_zero⟩⟩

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

section TangentChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
  {s : Line → M} (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s)

/-- The domain of the tangent chart at `l₀`: the points of the chart of `ℙ¹` at `l₀` mapped into
the chart of `M` at `s l₀`. -/
def tangentDomain (s : Line → M) (l₀ : Line) : Set Line :=
  (chartAt ℂ l₀).source ∩ s ⁻¹' (chartAt E (s l₀)).source

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M] in
theorem tangentDomain_isOpen (hsc : Continuous s) (l₀ : Line) :
    IsOpen (tangentDomain (E := E) s l₀) :=
  (chartAt ℂ l₀).open_source.inter ((chartAt E (s l₀)).open_source.preimage hsc)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M] in
theorem mem_tangentDomain_self (l₀ : Line) : l₀ ∈ tangentDomain (E := E) s l₀ :=
  ⟨mem_chart_source ℂ l₀, mem_chart_source E (s l₀)⟩

/-- **The tangent chart at `l₀`** of the pulled-back tangent bundle: the coordinate of the base
point and the fibre coordinate of the tangent vector in the chart of `M` at `s l₀`. -/
def tangentChart (l₀ : Line) :
    OpenPartialHomeomorph (SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) (ℂ × E) where
  toFun p := (chartAt ℂ l₀ p.val.1, (trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀) p.val.2).2)
  invFun y := ⟨((chartAt ℂ l₀).symm y.1, ⟨s ((chartAt ℂ l₀).symm y.1),
    curveTccInv (E := E) s ((chartAt ℂ l₀).symm y.1) l₀ y.2⟩), rfl⟩
  source := {p | p.val.1 ∈ tangentDomain (E := E) s l₀}
  target := {y | y.1 ∈ (chartAt ℂ l₀).target ∧ (chartAt ℂ l₀).symm y.1 ∈ tangentDomain (E := E) s l₀}
  map_source' := by
    intro p hp
    refine ⟨(chartAt ℂ l₀).map_source hp.1, ?_⟩
    simp only
    rw [(chartAt ℂ l₀).left_inv hp.1]
    exact hp
  map_target' := fun y hy => hy.2
  left_inv' := by
    rintro ⟨⟨l, ⟨b, v⟩⟩, hb⟩ hp
    simp only at hb
    subst hb
    have key : ∀ m, m = l → (⟨(m, ⟨s m, curveTccInv (E := E) s m l₀ (curveTcc (E := E) s l l₀ v)⟩), rfl⟩ :
        SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) = ⟨(l, ⟨s l, v⟩), rfl⟩ := by
      rintro m rfl
      rw [curveTcc_inv (l := m) (l₀ := l₀) hp.2 v]
    exact key _ ((chartAt ℂ l₀).left_inv hp.1)
  right_inv' := by
    intro y hy
    refine Prod.ext ((chartAt ℂ l₀).right_inv hy.1) (curveTcc_inv' hy.2.2 y.2)
  open_source := (tangentDomain_isOpen (E := E) hs.continuous l₀).preimage (continuous_fst.comp continuous_subtype_val)
  open_target := by
    have h := (chartAt ℂ l₀).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ l₀).open_target
      (tangentDomain_isOpen (E := E) hs.continuous l₀)
    exact h.preimage continuous_fst
  continuousOn_toFun := by
    have hfst : Continuous (fun p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        p.val.1) := continuous_fst.comp continuous_subtype_val
    refine ((chartAt ℂ l₀).continuousOn.comp hfst.continuousOn fun p hp => hp.1).prodMk ?_
    refine continuous_snd.comp_continuousOn
      ((trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀)).continuousOn.comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun p hp => ?_)
    show p.val.2.proj ∈ (trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀)).baseSet
    rw [p.property]
    exact hp.2
  continuousOn_invFun := by
    set ψ := chartAt ℂ l₀
    set triv := trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l₀)
    have hm : ContinuousOn (fun y : ℂ × E => ψ.symm y.1)
        {y | y.1 ∈ ψ.target ∧ ψ.symm y.1 ∈ tangentDomain (E := E) s l₀} :=
      ψ.continuousOn_symm.comp continuous_fst.continuousOn fun y hy => hy.1
    have hpair : ContinuousOn (fun y : ℂ × E =>
        (ψ.symm y.1, triv.toOpenPartialHomeomorph.symm (s (ψ.symm y.1), y.2)))
        {y | y.1 ∈ ψ.target ∧ ψ.symm y.1 ∈ tangentDomain (E := E) s l₀} := by
      refine hm.prodMk (triv.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((hs.continuous.comp_continuousOn hm).prodMk continuous_snd.continuousOn) fun y hy => ?_)
      show (s (ψ.symm y.1), y.2) ∈ triv.target
      rw [triv.target_eq]
      exact ⟨hy.2.2, mem_univ _⟩
    have hsub : ContinuousOn (fun y : ℂ × E =>
        (⟨(ψ.symm y.1, triv.toOpenPartialHomeomorph.symm (s (ψ.symm y.1), y.2)), rfl⟩ :
          SectionTangentTotal (ambientAtlas (E := E) (M := M)) s))
        {y | y.1 ∈ ψ.target ∧ ψ.symm y.1 ∈ tangentDomain (E := E) s l₀} :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.2 hpair
    exact hsub

theorem mem_tangentChart_source (p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) :
    p ∈ (tangentChart hs p.val.1).source :=
  mem_tangentDomain_self p.val.1

/-- The transitions between tangent charts are holomorphic. -/
theorem tangentChart_transitions (l₀ l₁ : Line) :
    ContDiffOn ℂ 1 ((tangentChart hs l₀).symm.trans (tangentChart hs l₁))
      ((tangentChart hs l₀).symm.trans (tangentChart hs l₁)).source := by
  set ψ₀ := chartAt ℂ l₀
  set ψ₁ := chartAt ℂ l₁
  set S := ((tangentChart hs l₀).symm.trans (tangentChart hs l₁)).source
  have hS : ∀ y ∈ S, y.1 ∈ ψ₀.target ∧ ψ₀.symm y.1 ∈ tangentDomain (E := E) s l₀ ∧
      ψ₀.symm y.1 ∈ tangentDomain (E := E) s l₁ := fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  have hL : ContDiffOn ℂ 1 (fun y : ℂ × E => ψ₁ (ψ₀.symm y.1)) S :=
    (chart_transition_contDiffOn l₁ l₀).comp contDiff_fst.contDiffOn
      fun y hy => ⟨(hS y hy).1, (hS y hy).2.2.1⟩
  have hA : ContDiffOn ℂ 1 (fun y : ℂ × E =>
      fderiv ℂ (chartAt E (s l₁) ∘ (chartAt E (s l₀)).symm) (curveRep (E := E) s l₀ y.1)) S := by
    refine ((fderiv_chart_transition_contDiffOn (s l₁) (s l₀)).of_le
      (by exact_mod_cast le_top)).comp
      (((curveRep_contDiffOn hs l₀).of_le le_top).comp contDiff_fst.contDiffOn
        fun y hy => ?_) fun y hy => ?_
    · have := mem_curveDomain (E := E) (s := s) (hS y hy).2.1.1 (hS y hy).2.1.2
      rwa [ψ₀.right_inv (hS y hy).1] at this
    · have hm := hS y hy
      refine ⟨(chartAt E (s l₀)).map_source hm.2.1.2, ?_⟩
      show (chartAt E (s l₀)).symm (chartAt E (s l₀) (s (ψ₀.symm y.1))) ∈
        (chartAt E (s l₁)).source
      rw [(chartAt E (s l₀)).left_inv hm.2.1.2]
      exact hm.2.2.2
  refine (hL.prodMk (hA.clm_apply contDiff_snd.contDiffOn)).congr fun y hy => ?_
  obtain ⟨-, hm₀, hm₁⟩ := hS y hy
  set m := ψ₀.symm y.1
  have hcomp : curveTcc (E := E) s m l₁ (curveTccInv (E := E) s m l₀ y.2) =
      fderiv ℂ (chartAt E (s l₁) ∘ (chartAt E (s l₀)).symm) (curveRep (E := E) s l₀ y.1) y.2 := by
    unfold curveTcc curveTccInv
    rw [tangentCoordChange_comp (I := 𝓘(ℂ,E)), tangentCoordChange_eq_fderiv_transition]
    · rfl
    · exact ⟨⟨by simpa using hm₀.2, by simp⟩, by simpa using hm₁.2⟩
  exact Prod.ext rfl hcomp

/-- The complex structure of the pulled-back tangent bundle of a curve, by the tangent charts. -/
def sectionTangentAtlasGen :
    Atlas (ℂ × E) (SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) :=
  ⟨ComplexManifold.coverAtlas (tangentChart hs) (fun p => ⟨p.val.1, mem_tangentChart_source hs p⟩),
    ComplexManifold.coverAtlas_isManifold _ _ (tangentChart_transitions hs)⟩

end TangentChart

/-- **The holomorphic pulled-back tangent bundle** of a holomorphic curve `s : ℙ¹ → M` in a complex
manifold modelled on a finite-dimensional space: the charts `(l', v) ↦ (z(l'), dφ v)` of a chart
`z` of `ℙ¹` and a chart `φ` of `M`. -/
def sectionTangentAtlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [FiniteDimensional ℂ E] (a : Atlas E M) (s : Line → M)
    (hs : Hol (inferInstance : ChartedSpace ℂ Line) a.charts s) :
    Atlas (ℂ × E) (SectionTangentTotal a s) := by
  let _ := a.charts
  have _ := a.manifold
  exact sectionTangentAtlasGen hs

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

section TangentSpec

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]

omit [FiniteDimensional ℂ E] in
/-- The fibre coordinate of a tangent vector in the chart at its own base point is a
differentiable function on the tangent bundle. -/
theorem mdifferentiableAt_tangentFibreCoord {x : M} {v : TangentBundle 𝓘(ℂ,E) M}
    (hv : v.proj = x) :
    MDifferentiableAt (𝓘(ℂ,E).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
      (fun w : TangentBundle 𝓘(ℂ,E) M => (trivializationAt E (TangentSpace 𝓘(ℂ,E)) x w).2) v := by
  subst hv
  set triv := trivializationAt E (TangentSpace 𝓘(ℂ,E)) v.proj
  have hsrc : v ∈ triv.source := by
    rw [triv.mem_source]; exact mem_chart_source E v.proj
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_snd.continuousAt.comp (triv.continuousOn.continuousAt
    (triv.open_source.mem_nhds hsrc)), ?_⟩
  simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, univ_prod_univ,
    differentiableWithinAt_univ]
  refine differentiableAt_snd.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ,E).prod 𝓘(ℂ,E)) v] with u hu
  have h1 : u.1 ∈ (chartAt E v.proj).target := by
    exact (TangentBundle.mem_chart_target_iff u v).1 hu.2
  set y := (chartAt E v.proj).symm u.1
  have hy : y ∈ (chartAt E v.proj).source := (chartAt E v.proj).map_target h1
  show tangentCoordChange 𝓘(ℂ,E) y v.proj y (tangentCoordChange 𝓘(ℂ,E) v.proj y y u.2) = u.2
  rw [tangentCoordChange_comp (I := 𝓘(ℂ,E))]
  · exact tangentCoordChange_self (by simpa using hy)
  · exact ⟨⟨by simpa using hy, by simp⟩, by simpa using hy⟩

variable {s : Line → M} (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s)

theorem tangentChart_holomorphic (l₀ : Line) :
    let _ := (sectionTangentAtlasGen hs).charts
    ContMDiffOn 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 (tangentChart hs l₀) (tangentChart hs l₀).source ∧
      ContMDiffOn 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 (tangentChart hs l₀).symm
        (tangentChart hs l₀).target :=
  coverAtlas_chart_holomorphic (tangentChart hs) _ (tangentChart_transitions hs) l₀

/-- The base point of the pulled-back tangent bundle is holomorphic. -/
theorem sectionTangentGen_base_holomorphic
    (p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s) :
    let _ := (sectionTangentAtlasGen hs).charts
    ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ) 1
      (fun q : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s => q.val.1) p := by
  let _ := (sectionTangentAtlasGen hs).charts
  set T := tangentChart hs p.val.1
  have hp : p ∈ T.source := mem_tangentChart_source hs p
  have hTp : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 T p :=
    (tangentChart_holomorphic hs p.val.1).1.contMDiffAt (T.open_source.mem_nhds hp)
  have hψ : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (chartAt ℂ p.val.1).symm (T p).1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ p.val.1).open_target.mem_nhds
      ((chartAt ℂ p.val.1).map_source (mem_chart_source ℂ _)))
  refine (hψ.comp p (contDiff_fst.contMDiff.contMDiffAt.comp p hTp)).congr_of_eventuallyEq ?_
  filter_upwards [T.open_source.mem_nhds hp] with q hq
  exact ((chartAt ℂ p.val.1).left_inv hq.1).symm

theorem sectionTangentAtlasGen_spec :
    let _ := (sectionTangentAtlasGen hs).charts
    ContMDiff 𝓘(ℂ,ℂ × E) (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) 1
      (Subtype.val : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s →
        Line × TangentBundle 𝓘(ℂ,E) M) ∧
    ∀ p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s,
      Injective (mfderiv 𝓘(ℂ,ℂ × E) (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) Subtype.val p) := by
  let _ := (sectionTangentAtlasGen hs).charts
  have hval : ∀ p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s,
      ContMDiffAt 𝓘(ℂ,ℂ × E) (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) 1
        (Subtype.val : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s →
          Line × TangentBundle 𝓘(ℂ,E) M) p := by
    intro p
    have hp : p ∈ (tangentChart hs p.val.1).source := mem_tangentChart_source hs p
    refine (sectionTangentGen_base_holomorphic hs p).prodMk ?_
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨?_, ?_⟩
    · have h : (fun q : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s => q.val.2.proj) =
          s ∘ (fun q => q.val.1) := funext fun q => q.property
      rw [h]
      exact (hs p.val.1).comp p (sectionTangentGen_base_holomorphic hs p)
    · show ContMDiffAt _ _ 1 (fun q : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s =>
        (trivializationAt E (TangentSpace 𝓘(ℂ,E)) p.val.2.proj q.val.2).2) p
      rw [p.property]
      have hTp : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 (tangentChart hs p.val.1) p :=
        (tangentChart_holomorphic hs p.val.1).1.contMDiffAt
          ((tangentChart hs p.val.1).open_source.mem_nhds hp)
      have hsnd : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,E) 1 (fun q => (tangentChart hs p.val.1 q).2) p :=
        (contDiff_snd.contMDiff.contMDiffAt).comp p hTp
      exact hsnd
  refine ⟨fun p => hval p, fun p => ?_⟩
  set l := p.val.1
  set T := tangentChart hs l
  have hp : p ∈ T.source := mem_tangentChart_source hs p
  have hTd : MDifferentiableAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) T p :=
    ((tangentChart_holomorphic hs l).1.contMDiffAt (T.open_source.mem_nhds hp)).mdifferentiableAt
      one_ne_zero
  have hTsd : MDifferentiableAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) T.symm (T p) :=
    ((tangentChart_holomorphic hs l).2.contMDiffAt
      (T.open_target.mem_nhds (T.map_source hp))).mdifferentiableAt one_ne_zero
  have hid : mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) (T.symm ∘ T) p =
      mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) id p := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [T.open_source.mem_nhds hp] with q hq
    exact T.left_inv hq
  rw [mfderiv_comp p hTsd hTd, mfderiv_id] at hid
  have hTinj : Injective (mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) T p) := by
    intro a b hab
    have ha := DFunLike.congr_fun hid a
    have hb := DFunLike.congr_fun hid b
    exact ha.symm.trans ((congrArg (mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) T.symm (T p)) hab).trans hb)
  set Φ : Line × TangentBundle 𝓘(ℂ,E) M → ℂ × E := fun x =>
    (chartAt ℂ l x.1, (trivializationAt E (TangentSpace 𝓘(ℂ,E)) (s l) x.2).2)
  have hΦT : Φ ∘ Subtype.val = T := rfl
  have hΦ : MDifferentiableAt (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) 𝓘(ℂ,ℂ × E) Φ p.val := by
    refine MDifferentiableAt.prodMk_space ?_ ?_
    · exact ((contMDiffOn_chart.contMDiffAt ((chartAt ℂ l).open_source.mem_nhds
        (mem_chart_source ℂ l))).mdifferentiableAt one_ne_zero).comp p.val mdifferentiableAt_fst
    · exact (mdifferentiableAt_tangentFibreCoord p.property).comp p.val mdifferentiableAt_snd
  have hcomp := mfderiv_comp p hΦ ((hval p).mdifferentiableAt one_ne_zero)
  rw [hΦT] at hcomp
  rw [hcomp] at hTinj
  intro a b hab
  exact hTinj (congrArg (mfderiv (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) 𝓘(ℂ,ℂ × E) Φ p.val) hab)

end TangentSpec

/-- The inclusion of the pulled-back tangent bundle into `ℙ¹ × TM` is holomorphic with injective
differential. -/
theorem sectionTangentAtlas_spec {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [FiniteDimensional ℂ E] (a : Atlas E M) (s : Line → M)
    (hs : Hol (inferInstance : ChartedSpace ℂ Line) a.charts s) :
    letI := a.charts
    letI := a.manifold
    letI := (sectionTangentAtlas a s hs).charts
    ContMDiff 𝓘(ℂ,ℂ × E) (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) 1
      (Subtype.val : SectionTangentTotal a s → Line × TangentBundle 𝓘(ℂ,E) M) ∧
    ∀ p : SectionTangentTotal a s, Injective (mfderiv 𝓘(ℂ,ℂ × E) (𝓘(ℂ,ℂ).prod (𝓘(ℂ,E).prod 𝓘(ℂ,E))) Subtype.val p) := by
  let _ := a.charts
  have _ := a.manifold
  exact sectionTangentAtlasGen_spec hs

section NormalSubmersion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
  {s : Line → M} (hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) 1 s) (hd : Module.finrank ℂ E = 3)
  (hi : ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l))

/-- The normal projection read in the tangent chart and the normal chart at `l₀`. -/
def normalProjectionRep (l₀ : Line) (y : ℂ × E) : Fin 3 → ℂ :=
  Fin.cons y.1 (planeProjection (normalRho hs hd hi l₀ y.1) (normalFrame hs hd hi l₀ y.2))

/-- The base coordinates at which the tangent vector of the curve has nonzero first component in
the frame at `l₀`. -/
def normalRepDomain (l₀ : Line) : Set ℂ :=
  curveDomain (E := E) s l₀ ∩ (fun z => normalRho hs hd hi l₀ z 0) ⁻¹' {0}ᶜ

theorem normalRepDomain_isOpen (l₀ : Line) : IsOpen (normalRepDomain hs hd hi l₀) :=
  ((continuous_apply 0).comp_continuousOn (normalRho_contDiffOn hs hd hi l₀).continuousOn).isOpen_inter_preimage
    (curveDomain_isOpen hs.continuous l₀) isClosed_singleton.isOpen_compl

theorem chart_mem_normalRepDomain {l₀ l : Line} (hl : l ∈ normalDomain hs hd hi l₀) :
    chartAt ℂ l₀ l ∈ normalRepDomain hs hd hi l₀ :=
  ⟨mem_curveDomain hl.1 hl.2.1, hl.2.2⟩

theorem normalProjectionRep_contDiffOn (l₀ : Line) :
    ContDiffOn ℂ 1 (normalProjectionRep hs hd hi l₀) (Prod.fst ⁻¹' normalRepDomain hs hd hi l₀) :=
  contDiffOn_fin_cons contDiff_fst.contDiffOn
    (planeProjection_contDiffOn ((normalRho_contDiffOn hs hd hi l₀).comp contDiff_fst.contDiffOn
      fun _ hy => hy.1) ((normalFrame hs hd hi l₀).contDiff.comp contDiff_snd).contDiffOn
      fun _ hy => hy.2)

/-- In the tangent and normal charts at `l₀` the normal projection is `normalProjectionRep`. -/
theorem normalChart_normalProjection (l₀ : Line)
    (q : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s)
    (hq : q.val.1 ∈ normalDomain hs hd hi l₀) :
    normalChart hs hd hi l₀ (normalProjection _ s q) =
      normalProjectionRep hs hd hi l₀ (tangentChart hs l₀ q) := by
  obtain ⟨⟨l, ⟨b, v⟩⟩, hb⟩ := q
  simp only at hb
  subst hb
  exact congrArg (Fin.cons (α := fun _ : Fin 3 => ℂ) (chartAt ℂ l₀ l))
    (normalFibreBar_mk hs hd hi (l := l) hq v)

theorem normalProjectionGen_submersion :
    let _ := (sectionTangentAtlasGen hs).charts
    let _ := (sectionNormalAtlasGen hs hd hi).charts
    ContMDiff 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ) 1 (normalProjection (ambientAtlas (E := E) (M := M)) s) ∧
    ∀ p, Surjective
      (mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ) (normalProjection (ambientAtlas (E := E) (M := M)) s) p) := by
  let _ := (sectionTangentAtlasGen hs).charts
  let _ := (sectionNormalAtlasGen hs hd hi).charts
  have hN : ∀ l₀, ContMDiffOn 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (normalChart hs hd hi l₀)
      (normalChart hs hd hi l₀).source ∧ ContMDiffOn 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1
      (normalChart hs hd hi l₀).symm (normalChart hs hd hi l₀).target := fun l₀ =>
    coverAtlas_chart_holomorphic (normalChart hs hd hi) _ (normalChart_transitions hs hd hi) l₀
  have hπ : ∀ p : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s,
      ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ) 1
        (normalProjection (ambientAtlas (E := E) (M := M)) s) p := by
    intro p
    set l := p.val.1
    set T := tangentChart hs l
    set N := normalChart hs hd hi l
    have hpT : p ∈ T.source := mem_tangentChart_source hs p
    have hl : l ∈ normalDomain hs hd hi l := mem_normalDomain_self hs hd hi l
    have hV : IsOpen {q : SectionTangentTotal (ambientAtlas (E := E) (M := M)) s |
        q.val.1 ∈ normalDomain hs hd hi l} :=
      (normalDomain_isOpen hs hd hi l).preimage (continuous_fst.comp continuous_subtype_val)
    have hTp : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 T p :=
      (tangentChart_holomorphic hs l).1.contMDiffAt (T.open_source.mem_nhds hpT)
    have hF : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ) 1 (normalProjectionRep hs hd hi l) (T p) :=
      ((normalProjectionRep_contDiffOn hs hd hi l).contDiffAt
        (((normalRepDomain_isOpen hs hd hi l).preimage continuous_fst).mem_nhds
          (chart_mem_normalRepDomain hs hd hi hl))).contMDiffAt
    have hNs : ContMDiffAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 N.symm
        (normalProjectionRep hs hd hi l (T p)) := by
      rw [← normalChart_normalProjection hs hd hi l p hl]
      exact (hN l).2.contMDiffAt (N.open_target.mem_nhds (N.map_source hl))
    refine (hNs.comp p (hF.comp p hTp)).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hl] with q hq
    show normalProjection _ s q = N.symm (normalProjectionRep hs hd hi l (T q))
    rw [← normalChart_normalProjection hs hd hi l q hq]
    exact (N.left_inv hq).symm
  refine ⟨hπ, fun p => ?_⟩
  set l := p.val.1
  set T := tangentChart hs l
  set N := normalChart hs hd hi l
  set Λ := normalFrame hs hd hi l
  set w₀ := (T p).2
  have hpT : p ∈ T.source := mem_tangentChart_source hs p
  have hl : l ∈ normalDomain hs hd hi l := mem_normalDomain_self hs hd hi l
  set G : (Fin 3 → ℂ) → ℂ × E := fun y => (y 0, w₀ + Λ.symm (Fin.cons 0
    (Fin.tail y - planeProjection (normalRho hs hd hi l (y 0)) (Λ w₀))))
  set q₀ := normalProjection (ambientAtlas (E := E) (M := M)) s p
  have hFG : ∀ y, normalProjectionRep hs hd hi l (G y) = y := by
    intro y
    simp only [normalProjectionRep, G]
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, map_add, planeProjection_cons,
      add_sub_cancel, Fin.cons_self_tail]
  have hNq : N q₀ = normalProjectionRep hs hd hi l (T p) :=
    normalChart_normalProjection hs hd hi l p hl
  have hGp : G (N q₀) = T p := by
    rw [hNq]
    refine Prod.ext rfl ?_
    simp only [G, normalProjectionRep, w₀, Λ, Fin.cons_zero, Fin.tail_cons, sub_self]
    have h00 : (Fin.cons 0 0 : Fin 3 → ℂ) = 0 := Matrix.cons_zero_zero
    rw [h00, map_zero, add_zero]
  set σ := T.symm ∘ G ∘ N
  have hσ : σ q₀ = p := by
    show T.symm (G (N q₀)) = p
    rw [hGp, T.left_inv hpT]
  have hright : ∀ q ∈ N.source, normalProjection _ s (σ q) = q := by
    intro q hq
    have hy : N q ∈ N.target := N.map_source hq
    have hGy : G (N q) ∈ T.target := ⟨hy.1, hy.2.1, hy.2.2.1⟩
    have hbase : (T.symm (G (N q))).val.1 ∈ normalDomain hs hd hi l := hy.2
    show normalProjection _ s (T.symm (G (N q))) = q
    rw [← N.left_inv (x := normalProjection _ s (T.symm (G (N q)))) hbase,
      normalChart_normalProjection hs hd hi l _ hbase, T.right_inv hGy, hFG, N.left_inv hq]
  have hGd : ContDiffOn ℂ 1 G {y | y 0 ∈ normalRepDomain hs hd hi l} := by
    have htail : ContDiff ℂ 1 (fun y : Fin 3 → ℂ => (Fin.tail y : Fin 2 → ℂ)) :=
      contDiff_pi.2 fun j => contDiff_apply ℂ ℂ j.succ
    have hP : ContDiffOn ℂ 1 (fun y : Fin 3 → ℂ =>
        planeProjection (normalRho hs hd hi l (y 0)) (Λ w₀)) {y | y 0 ∈ normalRepDomain hs hd hi l} :=
      planeProjection_contDiffOn ((normalRho_contDiffOn hs hd hi l).comp
        (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn fun _ hy => hy.1) contDiffOn_const
        fun _ hy => hy.2
    refine (contDiff_apply ℂ ℂ (0 : Fin 3)).contDiffOn.prodMk (contDiffOn_const.add ?_)
    exact Λ.symm.contDiff.comp_contDiffOn (contDiffOn_fin_cons contDiffOn_const
      (htail.contDiffOn.sub hP))
  have hN0 : N q₀ ∈ {y | y 0 ∈ normalRepDomain hs hd hi l} := by
    show (N q₀) 0 ∈ normalRepDomain hs hd hi l
    rw [hNq]
    exact chart_mem_normalRepDomain hs hd hi hl
  have hGo : IsOpen {y : Fin 3 → ℂ | y 0 ∈ normalRepDomain hs hd hi l} :=
    (normalRepDomain_isOpen hs hd hi l).preimage (continuous_apply 0)
  have hTs : ContMDiffAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,ℂ × E) 1 T.symm (G (N q₀)) := by
    rw [hGp]
    exact (tangentChart_holomorphic hs l).2.contMDiffAt (T.open_target.mem_nhds (T.map_source hpT))
  have hσd : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,ℂ × E) σ q₀ :=
    (hTs.comp q₀ ((hGd.contDiffAt (hGo.mem_nhds hN0)).contMDiffAt.comp q₀
      ((hN l).1.contMDiffAt (N.open_source.mem_nhds hl)))).mdifferentiableAt one_ne_zero
  have hπd : MDifferentiableAt 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ)
      (normalProjection (ambientAtlas (E := E) (M := M)) s) (σ q₀) := by
    rw [hσ]
    exact (hπ p).mdifferentiableAt one_ne_zero
  have hid : mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ)
      (normalProjection (ambientAtlas (E := E) (M := M)) s ∘ σ) q₀ =
      mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) id q₀ := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [N.open_source.mem_nhds hl] with q hq
    exact hright q hq
  rw [mfderiv_comp q₀ hπd hσd, mfderiv_id, hσ] at hid
  intro t
  exact ⟨mfderiv 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,ℂ × E) σ q₀ t, DFunLike.congr_fun hid t⟩

end NormalSubmersion

/-- **The normal projection is a holomorphic submersion** from the pulled-back tangent bundle onto
the normal bundle of a holomorphic curve with injective differential in a complex threefold. -/
theorem normalProjection_submersion {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [FiniteDimensional ℂ E] (a : Atlas E M) (hd : Module.finrank ℂ E = 3)
    (s : Line → M) (hs : Hol (inferInstance : ChartedSpace ℂ Line) a.charts s)
    (hi : letI := a.charts; ∀ l, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) s l)) :
    letI := (sectionTangentAtlas a s hs).charts
    letI := (sectionNormalAtlas a hd s hs hi).charts
    Hol (sectionTangentAtlas a s hs).charts (sectionNormalAtlas a hd s hs hi).charts (normalProjection a s) ∧
    ∀ p, Surjective (mfderiv 𝓘(ℂ,ℂ × E) 𝓘(ℂ,Fin 3 → ℂ) (normalProjection a s) p) := by
  let _ := a.charts
  have _ := a.manifold
  exact normalProjectionGen_submersion hs hd hi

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

namespace ComplexGeometry.ReducedAnalytic
open CategoryTheory Opposite TopologicalSpace

/-- A function on an open subset `U` of `Z ⊆ E` is locally the restriction of a holomorphic
function on an open subset of `E`. -/
def LocallyExtendible {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (U : Opens Z) (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ W : Set E, IsOpen W ∧ x.val.val ∈ W ∧ ∃ h : E → ℂ,
    ContDiffOn ℂ 1 h W ∧ ∀ y : U, y.val.val ∈ W → h y.val.val = f y

section Sections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem locallyExtendible_const (Z : Set E) (U : Opens Z) (c : ℂ) :
    LocallyExtendible Z U (fun _ => c) := fun x =>
  ⟨univ, isOpen_univ, mem_univ _, fun _ => c, contDiffOn_const, fun _ _ => rfl⟩

theorem locallyExtendible_add (Z : Set E) (U : Opens Z) {f g : U → ℂ}
    (hf : LocallyExtendible Z U f) (hg : LocallyExtendible Z U g) :
    LocallyExtendible Z U (f + g) := fun x => by
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  obtain ⟨W₂, hW₂, hx₂, h₂, hh₂, he₂⟩ := hg x
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩, h₁ + h₂,
    (hh₁.mono inter_subset_left).add (hh₂.mono inter_subset_right),
    fun y hy => by simp [he₁ y hy.1, he₂ y hy.2]⟩

theorem locallyExtendible_mul (Z : Set E) (U : Opens Z) {f g : U → ℂ}
    (hf : LocallyExtendible Z U f) (hg : LocallyExtendible Z U g) :
    LocallyExtendible Z U (f * g) := fun x => by
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  obtain ⟨W₂, hW₂, hx₂, h₂, hh₂, he₂⟩ := hg x
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩, h₁ * h₂,
    (hh₁.mono inter_subset_left).mul (hh₂.mono inter_subset_right),
    fun y hy => by simp [he₁ y hy.1, he₂ y hy.2]⟩

theorem locallyExtendible_neg (Z : Set E) (U : Opens Z) {f : U → ℂ}
    (hf : LocallyExtendible Z U f) : LocallyExtendible Z U (-f) := fun x => by
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  exact ⟨W₁, hW₁, hx₁, -h₁, hh₁.neg, fun y hy => by simp [he₁ y hy]⟩

end Sections

/-- The ring of locally extendible functions on an open subset of `Z`. -/
def sectionRing {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (U : Opens Z) : Subring (U → ℂ) where
  carrier := {f | LocallyExtendible Z U f}
  zero_mem' := locallyExtendible_const Z U 0
  one_mem' := locallyExtendible_const Z U 1
  add_mem' := locallyExtendible_add Z U
  mul_mem' := locallyExtendible_mul Z U
  neg_mem' := locallyExtendible_neg Z U

theorem locallyExtendible_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) {U V : Opens Z} (h : U ≤ V) {f : V → ℂ} (hf : LocallyExtendible Z V f) :
    LocallyExtendible Z U (fun x => f ⟨x.val, h x.property⟩) := fun x => by
  obtain ⟨W, hW, hx, g, hg, he⟩ := hf ⟨x.val, h x.property⟩
  exact ⟨W, hW, hx, g, hg, fun y hy => he ⟨y.val, h y.property⟩ hy⟩

/-- Restriction of locally extendible functions. -/
def restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) {U V : Opens Z} (h : U ≤ V) : sectionRing Z V →+* sectionRing Z U where
  toFun f := ⟨fun x => f.val ⟨x.val,h x.property⟩,locallyExtendible_restrict Z h f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The presheaf of locally extendible functions on `Z`. -/
def presheaf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) : TopCat.Presheaf CommRingCat (TopCat.of Z) where
  obj U := CommRingCat.of (sectionRing Z (unop U))
  map h := CommRingCat.ofHom (restrict Z (leOfHom h.unop))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Local extendibility as a local predicate. -/
def extendiblePredicate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z : Set E) :
    TopCat.LocalPredicate (fun _ : TopCat.of Z => ℂ) where
  pred {U} f := LocallyExtendible Z U f
  res {U V} i f hf := locallyExtendible_restrict Z (leOfHom i) hf
  locality {U} f hf x := by
    obtain ⟨V, hxV, i, hV⟩ := hf x
    obtain ⟨W, hW, hxW, g, hg, he⟩ := hV ⟨x.val, hxV⟩
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.isOpen
    have hxO : x.val.val ∈ O := by
      have : x.val ∈ Subtype.val ⁻¹' O := by rw [hOV]; exact hxV
      exact this
    refine ⟨W ∩ O, hW.inter hO, ⟨hxW, hxO⟩, g, hg.mono inter_subset_left, fun y hy => ?_⟩
    have hyV : y.val ∈ (V : Set Z) := by
      rw [← hOV]; exact hy.2
    exact he ⟨y.val, hyV⟩ hy.1

theorem presheaf_isSheaf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) : (presheaf Z).IsSheaf := by
  show CategoryTheory.Presheaf.IsSheaf _ _
  rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget CommRingCat)]
  exact TopCat.subpresheafToTypes.isSheaf (extendiblePredicate Z)

/-- The sheaf of locally extendible functions on `Z`. -/
def sheaf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) : TopCat.Sheaf CommRingCat (TopCat.of Z) := ⟨presheaf Z,presheaf_isSheaf Z⟩

/-- The trace on `Z` of an open subset of the ambient space. -/
def ambientTrace {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (U : Opens (Set.univ : Set E)) : Opens Z :=
  ⟨{x | (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set E)) ∈ U},
    U.isOpen.preimage (by fun_prop : Continuous fun x : Z => (⟨x.val, Set.mem_univ _⟩ : (Set.univ : Set E)))⟩

section Ambient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The restriction to `Z` of an ambient locally extendible function. -/
def ambientSectionRestriction (Z : Set E) (U : Opens (Set.univ : Set E))
    (s : sectionRing (Set.univ : Set E) U) : sectionRing Z (ambientTrace Z U) :=
  ⟨fun x => s.val ⟨⟨x.val.val,Set.mem_univ _⟩,x.property⟩, fun x => by
    obtain ⟨W, hW, hx, h, hh, he⟩ := s.property ⟨⟨x.val.val, Set.mem_univ _⟩, x.property⟩
    exact ⟨W, hW, hx, h, hh, fun y hy => he ⟨⟨y.val.val, Set.mem_univ _⟩, y.property⟩ hy⟩⟩

/-- `ambientSectionRestriction` as a ring homomorphism. -/
def ambientRestrictHom (Z : Set E) (U : Opens (Set.univ : Set E)) :
    sectionRing (Set.univ : Set E) U →+* sectionRing Z (ambientTrace Z U) where
  toFun := ambientSectionRestriction Z U
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The inclusion of `Z` into the ambient space. -/
def ambientInclusion (Z : Set E) : TopCat.of Z ⟶ TopCat.of (Set.univ : Set E) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, Set.mem_univ _⟩, by fun_prop⟩

/-- Restriction to `Z` as a morphism of presheaves on the ambient space. -/
def ambientRestriction (Z : Set E) :
    presheaf (Set.univ : Set E) ⟶
      (TopCat.Presheaf.pushforward CommRingCat (ambientInclusion Z)).obj (presheaf Z) where
  app U := CommRingCat.ofHom (ambientRestrictHom Z (unop U))
  naturality _ _ _ := rfl

end Ambient

/-- Restriction of ambient germs to germs on `Z`. -/
def ambientGermRestriction {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) :
    (presheaf (Set.univ : Set E)).stalk ⟨x.val,Set.mem_univ _⟩ →+* (presheaf Z).stalk x :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat ((ambientInclusion Z) x)).map (ambientRestriction Z) ≫
    (presheaf Z).stalkPushforward CommRingCat (ambientInclusion Z) x).hom

theorem ambientGermRestriction_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (U : Opens (Set.univ : Set E)) (x : Z) (hx : (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set E)) ∈ U)
    (s : sectionRing (Set.univ : Set E) U) :
    ambientGermRestriction Z x ((presheaf (Set.univ : Set E)).germ U ⟨x.val,Set.mem_univ _⟩ hx s) =
      (presheaf Z).germ (ambientTrace Z U) x hx (ambientSectionRestriction Z U s) := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U ((ambientInclusion Z) x) hx
    (ambientRestriction Z) s
  have h2 := congrArg (fun f => f.hom (ambientSectionRestriction Z U s))
    (TopCat.Presheaf.stalkPushforward_germ CommRingCat (ambientInclusion Z) (presheaf Z) U x hx)
  exact (congrArg (fun a => (TopCat.Presheaf.stalkPushforward CommRingCat (ambientInclusion Z)
    (presheaf Z) x).hom a) h1).trans h2

/-- The ideal of ambient germs vanishing on `Z`. -/
def vanishingIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) : Ideal ((presheaf (Set.univ : Set E)).stalk ⟨x.val,Set.mem_univ _⟩) :=
  RingHom.ker (ambientGermRestriction Z x)

theorem section_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Z : Set E} {U : Opens Z}
    {f g : sectionRing Z U} (h : ∀ y, f.val y = g.val y) : f = g :=
  Subtype.ext (funext h)

theorem ambientGermRestriction_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) : Surjective (ambientGermRestriction Z x) := by
  intro t
  obtain ⟨V, hxV, f, rfl⟩ := (presheaf Z).exists_germ_eq t
  obtain ⟨W, hW, hxW, h, hh, he⟩ := f.property ⟨x, hxV⟩
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.isOpen
  have hxO : x.val ∈ O := by
    have : x ∈ Subtype.val ⁻¹' O := by rw [hOV]; exact hxV
    exact this
  let U : Opens (Set.univ : Set E) :=
    ⟨{p | p.val ∈ W ∩ O}, (hW.inter hO).preimage continuous_subtype_val⟩
  let sU : sectionRing (Set.univ : Set E) U :=
    ⟨fun p => h p.val.val, fun p => ⟨W, hW, p.property.1, h, hh, fun _ _ => rfl⟩⟩
  have hxU : (⟨x.val, Set.mem_univ _⟩ : (Set.univ : Set E)) ∈ U := ⟨hxW, hxO⟩
  have hle : ambientTrace Z U ≤ V := fun y hy => by
    have : y ∈ Subtype.val ⁻¹' O := hy.2
    rw [hOV] at this; exact this
  refine ⟨(presheaf (Set.univ : Set E)).germ U _ hxU sU, ?_⟩
  rw [ambientGermRestriction_germ]
  refine TopCat.Presheaf.germ_ext (presheaf Z) (ambientTrace Z U) hxU (𝟙 _) (homOfLE hle) ?_
  apply section_ext
  intro y
  exact he ⟨y.val, hle y.property⟩ y.property.1

/-- The stalk of `O_Z` is the ambient stalk modulo the germs vanishing on `Z`. -/
def stalkQuotientEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) :
    ((presheaf (Set.univ : Set E)).stalk ⟨x.val,Set.mem_univ _⟩) ⧸ vanishingIdeal Z x ≃+*
      (presheaf Z).stalk x :=
  RingHom.quotientKerEquivOfSurjective (ambientGermRestriction_surjective Z x)

theorem stalkQuotientEquiv_mk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) (a : (presheaf (Set.univ : Set E)).stalk ⟨x.val,Set.mem_univ _⟩) :
    stalkQuotientEquiv Z x (Ideal.Quotient.mk _ a) = ambientGermRestriction Z x a := rfl

theorem vanishingIdeal_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) (a : (presheaf (Set.univ : Set E)).stalk ⟨x.val,Set.mem_univ _⟩) :
    a ∈ vanishingIdeal Z x ↔ ∃ U : Opens (Set.univ : Set E), ∃ hx : (⟨x.val,Set.mem_univ _⟩ : (Set.univ : Set E)) ∈ U,
      ∃ s : sectionRing (Set.univ : Set E) U, (presheaf (Set.univ : Set E)).germ U ⟨x.val,Set.mem_univ _⟩ hx s = a ∧
        ∀ y : ambientTrace Z U, (ambientSectionRestriction Z U s).val y = 0 := by
  constructor
  · intro ha
    obtain ⟨U, hxU, s, rfl⟩ := (presheaf (Set.univ : Set E)).exists_germ_eq a
    have h0 : (presheaf Z).germ (ambientTrace Z U) x hxU (ambientSectionRestriction Z U s) =
        (presheaf Z).germ (ambientTrace Z U) x hxU 0 := by
      refine (ambientGermRestriction_germ Z U x hxU s).symm.trans ((RingHom.mem_ker.1 ha).trans ?_)
      exact (map_zero (ConcreteCategory.hom ((presheaf Z).germ (ambientTrace Z U) x hxU))).symm
    obtain ⟨V, hxV, iU, iV, hV⟩ := (presheaf Z).germ_eq x hxU hxU _ _ h0
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.isOpen
    have hxO : x.val ∈ O := by
      have : x ∈ Subtype.val ⁻¹' O := by rw [hOV]; exact hxV
      exact this
    let U' : Opens (Set.univ : Set E) := U ⊓ ⟨{p | p.val ∈ O}, hO.preimage continuous_subtype_val⟩
    have hle : U' ≤ U := inf_le_left
    refine ⟨U', ⟨hxU, hxO⟩, (presheaf (Set.univ : Set E)).map (homOfLE hle).op s, ?_, fun y => ?_⟩
    · exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    · have hyV : y.val ∈ V := by
        have : y.val ∈ Subtype.val ⁻¹' O := y.property.2
        rw [hOV] at this; exact this
      have := congrArg (fun f : sectionRing Z V => f.val ⟨y.val, hyV⟩) hV
      exact this
  · rintro ⟨U, hxU, s, rfl, hs⟩
    have : ambientSectionRestriction Z U s = 0 := section_ext hs
    refine RingHom.mem_ker.2 ((ambientGermRestriction_germ Z U x hxU s).trans ?_)
    rw [this]
    exact map_zero (ConcreteCategory.hom ((presheaf Z).germ (ambientTrace Z U) x hxU))

section Evaluation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluation of sections at a point. -/
def evalSection (Z : Set E) {U : Opens Z} (x : Z) (hx : x ∈ U) : sectionRing Z U →+* ℂ where
  toFun f := f.val ⟨x, hx⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- Evaluation at `x` on the sections over an open neighbourhood of `x`. -/
def evalAt (Z : Set E) (x : TopCat.of Z) (U : OpenNhds x) :
    (presheaf Z).obj (op U.1) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom (evalSection Z x U.2)

/-- The evaluation cocone over the neighbourhoods of `x`. -/
def evaluateCocone (Z : Set E) (x : TopCat.of Z) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ presheaf Z) :=
  ⟨CommRingCat.of ℂ, ⟨fun U => evalAt Z x (unop U), fun _ _ _ => rfl⟩⟩

/-- Evaluation of germs, as a morphism of rings. -/
def evaluateStalkHom (Z : Set E) (x : TopCat.of Z) : (presheaf Z).stalk x ⟶ CommRingCat.of ℂ :=
  Limits.colimit.desc _ (evaluateCocone Z x)

end Evaluation

/-- Evaluation of germs of `O_Z` at their base point. -/
def evaluateStalk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) : (presheaf Z).stalk x →+* ℂ := (evaluateStalkHom Z x).hom

theorem evaluateStalk_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (U : Opens Z) (x : U) (f : sectionRing Z U) :
    evaluateStalk Z x.val ((presheaf Z).germ U x.val x.property f) = f.val x := by
  have h : (presheaf Z).germ U x.val x.property ≫ evaluateStalkHom Z x.val =
      evalAt Z x.val ⟨U, x.property⟩ := Limits.colimit.ι_desc _ _
  exact congrArg (fun a => a.hom f) h

theorem evaluateStalk_isUnit_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) (a : (presheaf Z).stalk x) : IsUnit a ↔ evaluateStalk Z x a ≠ 0 := by
  constructor
  · intro ha
    exact (ha.map (evaluateStalk Z x)).ne_zero
  · intro ha
    obtain ⟨U, hxU, f, rfl⟩ := (presheaf Z).exists_germ_eq a
    have hfx : f.val ⟨x, hxU⟩ ≠ 0 := by
      have := evaluateStalk_germ Z U ⟨x, hxU⟩ f
      rw [← this]; exact ha
    obtain ⟨W, hW, hxW, h, hh, he⟩ := f.property ⟨x, hxU⟩
    have hO : IsOpen (W ∩ h ⁻¹' {0}ᶜ) :=
      (hh.continuousOn).isOpen_inter_preimage hW isOpen_compl_singleton
    let V : Opens Z := U ⊓ ⟨Subtype.val ⁻¹' (W ∩ h ⁻¹' {0}ᶜ), hO.preimage continuous_subtype_val⟩
    have hle : V ≤ U := inf_le_left
    have hxV : x ∈ V := ⟨hxU, hxW, by
      show h x.val ≠ 0
      rw [he ⟨x, hxU⟩ hxW]; exact hfx⟩
    have hne : ∀ y : V, f.val ⟨y.val, hle y.property⟩ ≠ 0 := fun y => by
      rw [← he ⟨y.val, hle y.property⟩ y.property.2.1]; exact y.property.2.2
    let g : sectionRing Z V := ⟨fun y => (f.val ⟨y.val, hle y.property⟩)⁻¹, fun y => by
      obtain ⟨W', hW', hyW', h', hh', he'⟩ := f.property ⟨y.val, hle y.property⟩
      have hO' : IsOpen (W' ∩ h' ⁻¹' {0}ᶜ) :=
        (hh'.continuousOn).isOpen_inter_preimage hW' isOpen_compl_singleton
      refine ⟨W' ∩ h' ⁻¹' {0}ᶜ, hO', ⟨hyW', ?_⟩, fun z => (h' z)⁻¹,
        (hh'.mono inter_subset_left).inv (fun z hz => hz.2), fun y' hy' => ?_⟩
      · show h' y.val.val ≠ 0
        rw [he' _ hyW']; exact hne y
      · show (h' y'.val.val)⁻¹ = (f.val ⟨y'.val, hle y'.property⟩)⁻¹
        rw [he' ⟨y'.val, hle y'.property⟩ hy'.1]⟩
    let f' : sectionRing Z V := restrict Z hle f
    have hres : (presheaf Z).germ U x hxU f = (presheaf Z).germ V x hxV f' :=
      (TopCat.Presheaf.germ_res_apply (presheaf Z) (homOfLE hle) x hxV f).symm
    have hprod : f' * g = 1 :=
      section_ext fun y => mul_inv_cancel₀ (hne y)
    refine IsUnit.of_mul_eq_one ((presheaf Z).germ V x hxV g) ?_
    rw [hres]
    exact (map_mul (ConcreteCategory.hom ((presheaf Z).germ V x hxV)) f' g).symm.trans
      ((congrArg (ConcreteCategory.hom ((presheaf Z).germ V x hxV)) hprod).trans (map_one _))

theorem localReducedStalk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) (x : Z) :
    IsLocalRing ((presheaf Z).stalk x) ∧ IsReduced ((presheaf Z).stalk x) ∧
      ∀ a : (presheaf Z).stalk x, IsUnit a ↔ evaluateStalk Z x a ≠ 0 := by
  have hu := evaluateStalk_isUnit_iff Z x
  refine ⟨?_, ?_, hu⟩
  · have : Nontrivial ((presheaf Z).stalk x) := ⟨⟨0, 1, fun h => by
      have := congrArg (evaluateStalk Z x) h
      simp at this⟩⟩
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases ha : evaluateStalk Z x a = 0
    · right; rw [hu, map_sub, map_one, ha]; simp
    · left; exact (hu a).2 ha
  · refine ⟨fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := ha
    obtain ⟨U, hxU, f, rfl⟩ := (presheaf Z).exists_germ_eq a
    have h0 : (presheaf Z).germ U x hxU (f ^ n) = (presheaf Z).germ U x hxU 0 := by
      rw [map_pow, hn, map_zero]
    obtain ⟨V, hxV, iU, iV, hV⟩ := (presheaf Z).germ_eq x hxU hxU _ _ h0
    have hfV : (presheaf Z).map iU.op f = 0 := section_ext fun y => by
      have := congrArg (fun g : sectionRing Z V => g.val y) hV
      exact eq_zero_of_pow_eq_zero this
    rw [← TopCat.Presheaf.germ_res_apply (presheaf Z) iU x hxV, hfV, map_zero]

/-- A zero set of finitely many holomorphic functions on an open subset of `ℂⁿ`. -/
structure ZeroModel where
  dimension : ℕ
  equations : ℕ
  domain : Opens (Fin dimension → ℂ)
  defining : (Fin dimension → ℂ) → (Fin equations → ℂ)
  holomorphic : ContDiffOn ℂ 1 defining domain

/-- The zero set of a zero model. -/
def ZeroModel.support (Z : ZeroModel) : Set (Fin Z.dimension → ℂ) :=
  {x | x ∈ Z.domain ∧ Z.defining x = 0}

/-- The zero set of a zero model, as a space. -/
abbrev ZeroModel.Space (Z : ZeroModel) := Z.support

theorem zeroModelTopology (Z : ZeroModel) :
    T2Space Z.Space ∧ SecondCountableTopology Z.Space ∧ LocallyCompactSpace Z.Space := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hlc : IsLocallyClosed Z.support := by
    refine ((isLocallyClosed_tfae Z.support).out 2 0).1 fun x hx => ?_
    refine ⟨Z.domain, Z.domain.isOpen.mem_nhds hx.1, ?_⟩
    have hc : Continuous ((Z.domain : Set (Fin Z.dimension → ℂ)).restrict Z.defining) :=
      Z.holomorphic.continuousOn.restrict
    have : @Subtype.val _ (· ∈ (Z.domain : Set (Fin Z.dimension → ℂ))) ⁻¹' Z.support =
        ((Z.domain : Set (Fin Z.dimension → ℂ)).restrict Z.defining) ⁻¹' {0} := by
      ext p
      simp [ZeroModel.support]
      rfl
    rw [this]
    exact isClosed_singleton.preimage hc
  exact hlc.locallyCompactSpace

/-- `Z ⊆ E` with its sheaf of locally extendible functions, as a locally ringed space. -/
def locallyRingedSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) : AlgebraicGeometry.LocallyRingedSpace where
  carrier := TopCat.of Z
  presheaf := presheaf Z
  IsSheaf := presheaf_isSheaf Z
  isLocalRing := fun x => (localReducedStalk Z x).1

/-- A locally ringed space with evaluation of germs at their base points. -/
structure EvaluatedSpace where
  ringed : AlgebraicGeometry.LocallyRingedSpace
  evaluate : ∀ x : ringed.toTopCat, ringed.presheaf.stalk x →+* ℂ

/-- The underlying space of an evaluated space. -/
abbrev EvaluatedSpace.Space (A : EvaluatedSpace) := A.ringed.toTopCat

/-- `Z ⊆ E` as an evaluated space. -/
def evaluatedSubset {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Set E) : EvaluatedSpace := ⟨locallyRingedSpace Z,evaluateStalk Z⟩

/-- The restriction of an evaluated space to an open subset. -/
def EvaluatedSpace.restrict (A : EvaluatedSpace) (U : Opens A.Space) : EvaluatedSpace where
  ringed := A.ringed.restrict (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    U.isOpen.isOpenEmbedding_subtypeVal
  evaluate x := (A.evaluate x.val).comp
    (A.ringed.restrictStalkIso (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      U.isOpen.isOpenEmbedding_subtypeVal x).hom.hom

/-- A morphism of locally ringed spaces compatible with evaluation. -/
structure EvaluatedMap (A B : EvaluatedSpace) where
  map : A.ringed ⟶ B.ringed
  evaluation : ∀ (x : A.Space) (a : B.ringed.presheaf.stalk (map.base x)),
    A.evaluate x (map.toHom.stalkMap x a) = B.evaluate (map.base x) a

/-- An isomorphism of locally ringed spaces compatible with evaluation. -/
structure EvaluatedIso (A B : EvaluatedSpace) where
  iso : A.ringed ≅ B.ringed
  evaluation_hom : ∀ (x : A.Space) (a : B.ringed.presheaf.stalk (iso.hom.base x)),
    A.evaluate x (iso.hom.toHom.stalkMap x a) = B.evaluate (iso.hom.base x) a
  evaluation_inv : ∀ (x : B.Space) (a : A.ringed.presheaf.stalk (iso.inv.base x)),
    B.evaluate x (iso.inv.toHom.stalkMap x a) = A.evaluate (iso.inv.base x) a

/-- Holomorphic maps between subsets of normed spaces: continuous maps that are locally
restrictions of holomorphic maps of the ambient spaces. -/
def Hol {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Z : Set E) (W : Set F) (f : Z → W) : Prop :=
  Continuous f ∧ ∀ x : Z, ∃ V : Set E, IsOpen V ∧ x.val ∈ V ∧ ∃ g : E → F,
    ContDiffOn ℂ 1 g V ∧ ∀ y : Z, y.val ∈ V → g y.val = (f y).val

theorem locallyExtendible_pullback {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Z : Set E) (W : Set F) (f : Z → W) (hf : Hol Z W f) (U : Opens W) (s : sectionRing W U) :
    LocallyExtendible Z (U.comap ⟨f,hf.1⟩) (fun x => s.val ⟨f x.val,x.property⟩) := fun x => by
  obtain ⟨V, hV, hxV, g, hg, hge⟩ := hf.2 x.val
  obtain ⟨W', hW', hxW', h, hh, hhe⟩ := s.property ⟨f x.val, x.property⟩
  have hO : IsOpen (V ∩ g ⁻¹' W') := hg.continuousOn.isOpen_inter_preimage hV hW'
  refine ⟨V ∩ g ⁻¹' W', hO, ⟨hxV, ?_⟩, h ∘ g, hh.comp (hg.mono inter_subset_left)
    (fun y hy => hy.2), fun y hy => ?_⟩
  · show g x.val.val ∈ W'
    rw [hge x.val hxV]; exact hxW'
  · have h1 := hge y.val hy.1
    have h2 : (f y.val).val ∈ W' := by rw [← h1]; exact hy.2
    show h (g y.val.val) = s.val ⟨f y.val, y.property⟩
    rw [h1]
    exact hhe ⟨f y.val, y.property⟩ h2

/-- Pullback of locally extendible functions along a holomorphic map. -/
def pullback {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (Z : Set E) (W : Set F) (f : Z → W) (hf : Hol Z W f) (U : Opens W) :
    sectionRing W U →+* sectionRing Z (U.comap ⟨f,hf.1⟩) where
  toFun s := ⟨fun x => s.val ⟨f x.val,x.property⟩,locallyExtendible_pullback Z W f hf U s⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- Biholomorphisms between subsets of normed spaces. -/
def Bihol {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Z : Set E) (W : Set F) (e : Z ≃ₜ W) : Prop :=
  Hol Z W e ∧ Hol W Z e.symm

theorem hol_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (Z : Set E) (W : Set F) (V : Set G) (f : Z → W) (g : W → V)
    (hf : Hol Z W f) (hg : Hol W V g) : Hol Z V (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun x => ?_⟩
  obtain ⟨V₁, hV₁, hx₁, g₁, hg₁, he₁⟩ := hf.2 x
  obtain ⟨V₂, hV₂, hx₂, g₂, hg₂, he₂⟩ := hg.2 (f x)
  have hO : IsOpen (V₁ ∩ g₁ ⁻¹' V₂) := hg₁.continuousOn.isOpen_inter_preimage hV₁ hV₂
  refine ⟨V₁ ∩ g₁ ⁻¹' V₂, hO, ⟨hx₁, ?_⟩, g₂ ∘ g₁, hg₂.comp (hg₁.mono inter_subset_left)
    (fun y hy => hy.2), fun y hy => ?_⟩
  · show g₁ x.val ∈ V₂
    rw [he₁ x hx₁]; exact hx₂
  · have h1 := he₁ y hy.1
    have h2 : (f y).val ∈ V₂ := by rw [← h1]; exact hy.2
    show g₂ (g₁ y.val) = (g (f y)).val
    rw [h1]
    exact he₂ (f y) h2

theorem pullback_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (Z : Set E) (W : Set F) (V : Set G) (f : Z → W) (g : W → V)
    (hf : Hol Z W f) (hg : Hol W V g) (U : Opens V) :
    pullback Z V (g ∘ f) (hol_comp Z W V f g hf hg) U =
      (pullback Z W f hf (U.comap ⟨g,hg.1⟩)).comp (pullback W V g hg U) := rfl

theorem hol_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z : Set E) :
    Hol Z Z id :=
  ⟨continuous_id, fun _ => ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, fun _ _ => rfl⟩⟩

theorem pullback_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Z : Set E) (U : Opens Z) : pullback Z Z id (hol_id Z) U = RingHom.id _ := rfl

section Tools

/-- In finite dimension a complex `C¹` atlas is a `C^∞` atlas. -/

theorem isManifold_infty_of_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M] : IsManifold 𝓘(ℂ,E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (contDiffGroupoid 1 𝓘(ℂ,E)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq, Function.id_comp, Function.comp_id] at h1 ⊢
  exact ComplexManifold.contDiffOn_infty_of_one (e.symm ≫ₕ e').open_source h1

/-- In finite dimension a holomorphic map between complex manifolds is `C^∞`. -/
theorem contMDiff_infty_of_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) 1 N] {f : M → N}
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f := by
  have := isManifold_infty_of_one (E := E) (M := M)
  have := isManifold_infty_of_one (E := F) (M := N)
  rw [contMDiff_iff] at hf ⊢
  refine ⟨hf.1, fun x y => ?_⟩
  have hO : IsOpen ((extChartAt 𝓘(ℂ,E) x).target ∩
      (extChartAt 𝓘(ℂ,E) x).symm ⁻¹' (f ⁻¹' (extChartAt 𝓘(ℂ,F) y).source)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source y).preimage hf.1)
  exact ComplexManifold.contDiffOn_infty_of_one hO (hf.2 x y)

theorem EvaluatedSpace.evaluate_specializes (A : EvaluatedSpace) {x x' : A.Space} (h : x = x')
    (a : A.ringed.presheaf.stalk x') :
    A.evaluate x (A.ringed.presheaf.stalkSpecializes (specializes_of_eq h) a) = A.evaluate x' a := by
  subst h
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- An isomorphism of locally ringed spaces whose stalk maps commute with evaluation is an
isomorphism of evaluated spaces: compatibility of the inverse is automatic. -/
def EvaluatedIso.ofHom (A B : EvaluatedSpace) (e : A.ringed ≅ B.ringed)
    (h : ∀ (x : A.Space) (a : B.ringed.presheaf.stalk (e.hom.base x)),
      A.evaluate x (e.hom.toHom.stalkMap x a) = B.evaluate (e.hom.base x) a) :
    EvaluatedIso A B where
  iso := e
  evaluation_hom := h
  evaluation_inv y a := by
    have hx : e.hom.base (e.inv.base y) = y := by simp
    let x := e.inv.base y
    have hx' : x = e.inv.base (e.hom.base x) := by simp [x]
    let c := e.inv.stalkMap (e.hom.base x)
      (A.ringed.presheaf.stalkSpecializes (specializes_of_eq hx'.symm) a)
    have hc : e.hom.stalkMap x c = a := by
      simp only [c, AlgebraicGeometry.LocallyRingedSpace.stalkMap_inv_hom_apply,
        TopCat.Presheaf.stalkSpecializes_comp_apply]
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    have h1 := AlgebraicGeometry.LocallyRingedSpace.stalkMap_hom_inv_apply e y c
    have h2 := h x c
    calc B.evaluate y (e.inv.toHom.stalkMap y a)
        = B.evaluate y (e.inv.stalkMap y (e.hom.stalkMap x c)) := by rw [hc]; rfl
      _ = B.evaluate y (B.ringed.presheaf.stalkSpecializes _ c) := by rw [h1]
      _ = B.evaluate (e.hom.base x) c := B.evaluate_specializes hx.symm c
      _ = A.evaluate x (e.hom.stalkMap x c) := h2.symm
      _ = A.evaluate x a := by rw [hc]

end Tools

/-- An isomorphism of evaluated spaces from a homeomorphism and compatible ring isomorphisms of
sections commuting with evaluation of germs. -/
def EvaluatedIso.ofSections (A B : EvaluatedSpace) (h : A.Space ≃ₜ B.Space)
    (φ : ∀ V : Opens B.Space, B.ringed.presheaf.obj (op V) ≅
      A.ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo h).hom).obj V)))
    (hnat : ∀ {V W : Opens B.Space} (i : W ⟶ V), B.ringed.presheaf.map i.op ≫ (φ W).hom =
      (φ V).hom ≫ A.ringed.presheaf.map ((Opens.map (TopCat.isoOfHomeo h).hom).map i).op)
    (hev : ∀ (V : Opens B.Space) (x : A.Space) (hx : h x ∈ V) (s : B.ringed.presheaf.obj (op V)),
      A.evaluate x (A.ringed.presheaf.germ _ x hx ((φ V).hom s)) =
        B.evaluate (h x) (B.ringed.presheaf.germ V (h x) hx s)) :
    EvaluatedIso A B :=
  EvaluatedIso.ofHom A B
    (AlgebraicGeometry.LocallyRingedSpace.isoOfSheafedSpaceIso
      (AlgebraicGeometry.SheafedSpace.isoMk
        (AlgebraicGeometry.PresheafedSpace.isoOfComponents (TopCat.isoOfHomeo h)
          (NatIso.ofComponents (fun V => (φ V.unop).symm) (fun {V W} f => by
            change _ ≫ (φ W.unop).inv = (φ V.unop).inv ≫ _
            have hf := hnat f.unop
            rw [Quiver.Hom.op_unop] at hf
            rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
            rfl)))))
    (fun x a => by
      obtain ⟨V, hV, s, rfl⟩ := B.ringed.presheaf.exists_germ_eq a
      exact (congrArg (A.evaluate x)
        (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply _ V x hV s)).trans (hev V x hV s))

theorem EvaluatedIso.ofSections_base (A B : EvaluatedSpace) (h : A.Space ≃ₜ B.Space) (φ) (hnat)
    (hev) (x : A.Space) : (EvaluatedIso.ofSections A B h φ hnat hev).iso.hom.base x = h x := rfl

/-- A complex manifold as an evaluated space: its sheaf of holomorphic functions with evaluation of
germs. -/
def manifoldEvaluated {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) : EvaluatedSpace :=
  letI := a.charts
  { ringed := ChartedSpace.locallyRingedSpace 𝓘(ℂ,E) M
    evaluate := smoothSheafCommRing.eval 𝓘(ℂ,E) 𝓘(ℂ,ℂ) M ℂ }

section ManifoldComparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M]

/-- Pulling a locally extendible function back along a holomorphic map into an open subset of `E`
gives a holomorphic function. -/
theorem locallyExtendible_comp_holomorphic (Ω : Opens E) (V : Opens Ω) {s : V → ℂ}
    (hs : LocallyExtendible (Ω : Set E) V s) {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ,E) 1 N] (g : N → V)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (fun y => ((g y).val.val : E))) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 (s ∘ g) := by
  intro y
  obtain ⟨W, hW, hyW, h, hh, he⟩ := hs (g y)
  have hev : (fun y' => h ((g y').val.val)) =ᶠ[𝓝 y] s ∘ g := by
    filter_upwards [(hW.preimage hg.continuous).mem_nhds hyW] with y' hy'
    exact he (g y') hy'
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 (fun y' => h ((g y').val.val)) y :=
    ((hh.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y (hg y)
  exact hc.congr_of_eventuallyEq hev.symm

/-- A holomorphic function on an open subset of `E`, read through a holomorphic map defined on that
open subset, is locally extendible. -/
theorem locallyExtendible_of_holomorphic (Ω : Opens E) (V : Opens Ω) (f : V → ℂ)
    (hf : ∀ O : Opens E, ∀ hO : ∀ z ∈ O, ∃ hz : z ∈ Ω, (⟨z, hz⟩ : Ω) ∈ V,
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 (fun w : O => f ⟨⟨w.val, (hO w.val w.property).1⟩,
        (hO w.val w.property).2⟩)) :
    LocallyExtendible (Ω : Set E) V f := by
  classical
  intro x
  let W : Set E := {z | ∃ hz : z ∈ Ω, (⟨z, hz⟩ : Ω) ∈ V}
  have hWo : IsOpen W := by
    have h1 : IsOpen (Subtype.val '' (V : Set Ω)) := Ω.isOpen.isOpenMap_subtype_val _ V.isOpen
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨hz, hv⟩; exact ⟨⟨z, hz⟩, hv, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.property, hp⟩
  let O : Opens E := ⟨W, hWo⟩
  have hO : ∀ z ∈ O, ∃ hz : z ∈ Ω, (⟨z, hz⟩ : Ω) ∈ V := fun z hz => hz
  let h : E → ℂ := fun z => if hz : z ∈ W then f ⟨⟨z, hz.1⟩, hz.2⟩ else 0
  have hres : (fun w : O => h w.val) = fun w : O => f ⟨⟨w.val, (hO w.val w.property).1⟩,
      (hO w.val w.property).2⟩ := funext fun w => dif_pos w.property
  have hc := hf O hO
  rw [← hres] at hc
  refine ⟨W, hWo, ⟨x.val.property, x.property⟩, h, fun z hz => ?_, fun y hy => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 (fun w : O => h w.val) ⟨z, hz⟩ := hc _
    rw [contMDiffAt_subtype_iff] at h1
    exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
  · show h y.val.val = f y
    simp only [h, dif_pos hy]
    rfl

end ManifoldComparison

/-- The ring isomorphism between locally extendible functions on an open subset of `Ω` and
holomorphic functions on its preimage under a biholomorphism `e : M ≃ Ω`. -/
def manifoldSectionEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] (a : Atlas E M)
    (Ω : Opens E) (e : M ≃ₜ Ω)
    (he : _root_.ComplexGeometry.Bihol a.charts (inferInstance : ChartedSpace E Ω) e)
    (V : Opens Ω) :
    letI := a.charts
    sectionRing (Ω : Set E) V ≃+*
      ContMDiffMap 𝓘(ℂ,E) 𝓘(ℂ,ℂ) (⟨e ⁻¹' V, V.isOpen.preimage e.continuous⟩ : Opens M) ℂ ∞ :=
  letI := a.charts
  haveI := a.manifold
  let U : Opens M := ⟨e ⁻¹' V, V.isOpen.preimage e.continuous⟩
  { toFun := fun s => ⟨fun y => s.val ⟨e y.val, y.property⟩,
      contMDiff_infty_of_one (locallyExtendible_comp_holomorphic Ω V s.property (N := U)
        (fun y => ⟨e y.val, y.property⟩)
        (contMDiff_subtype_val.comp (he.1.comp contMDiff_subtype_val)))⟩
    invFun := fun φ => ⟨fun x => φ.1 ⟨e.symm x.val, by
        show e (e.symm x.val) ∈ V
        rw [e.apply_symm_apply]; exact x.property⟩,
      locallyExtendible_of_holomorphic Ω V _ fun O hO => by
        have hOΩ : O ≤ Ω := fun z hz => (hO z hz).1
        let ρ : O → U := fun w => ⟨e.symm ⟨w.val, (hO w.val w.property).1⟩, by
          show e (e.symm _) ∈ V
          rw [e.apply_symm_apply]; exact (hO w.val w.property).2⟩
        have hρ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1 ρ :=
          (ComplexManifold.holomorphic_into_open_iff U ρ).2
            (he.2.comp (contMDiff_inclusion hOΩ))
        exact (φ.2.of_le (by exact_mod_cast le_top)).comp hρ⟩
    left_inv := fun s => Subtype.ext (funext fun x =>
      congrArg s.val (Subtype.ext (e.apply_symm_apply x.val)))
    right_inv := fun φ => Subtype.ext (funext fun y =>
      congrArg φ.1 (Subtype.ext (e.symm_apply_apply y.val)))
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

theorem manifoldEvaluated_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] (a : Atlas E M) (U : Opens M) (x : M) (hx : x ∈ U) :
    letI := a.charts
    ∀ f : (smoothSheafCommRing 𝓘(ℂ,E) 𝓘(ℂ,ℂ) M ℂ).presheaf.obj (op U),
    smoothSheafCommRing.eval 𝓘(ℂ,E) 𝓘(ℂ,ℂ) M ℂ x
      ((smoothSheafCommRing 𝓘(ℂ,E) 𝓘(ℂ,ℂ) M ℂ).presheaf.germ U x hx f) = f ⟨x, hx⟩ := by
  let _ := a.charts
  intro f
  exact smoothSheafCommRing.eval_germ U x hx f

/-- A complex manifold biholomorphic to an open subset `Ω` of `E` is isomorphic, as an evaluated
space, to `Ω` with its sheaf of locally extendible functions. -/
def manifoldSheafComparison {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] (a : Atlas E M)
    (Ω : Opens E) (e : M ≃ₜ Ω)
    (he : _root_.ComplexGeometry.Bihol a.charts (inferInstance : ChartedSpace E Ω) e) :
    EvaluatedIso (manifoldEvaluated a) (evaluatedSubset (Ω : Set E)) :=
  letI := a.charts
  EvaluatedIso.ofSections (manifoldEvaluated a) (evaluatedSubset (Ω : Set E)) e
    (fun V => by exact (manifoldSectionEquiv a Ω e he V).toCommRingCatIso)
    (fun _ => rfl)
    (fun V x hx s => (manifoldEvaluated_germ a _ x hx _).trans
      (evaluateStalk_germ (Ω : Set E) V ⟨e x, hx⟩ s).symm)

theorem manifoldSheafComparison_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M] (a : Atlas E M)
    (Ω : Opens E) (e : M ≃ₜ Ω)
    (he : _root_.ComplexGeometry.Bihol a.charts (inferInstance : ChartedSpace E Ω) e) (x : M) :
    (manifoldSheafComparison a Ω e he).iso.hom.base x = e x := rfl

section Transport

variable (A : EvaluatedSpace) {X : Type} [TopologicalSpace X] (e : X ≃ₜ A.Space)

/-- The map of stalks from the transported presheaf at `x` to the original stalk at `e x`. -/
def transportStalkMap (x : TopCat.of X) :
    ((TopCat.Presheaf.pushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
      A.ringed.presheaf).stalk x ⟶ A.ringed.presheaf.stalk (e x) :=
  ((TopCat.Presheaf.pushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
      A.ringed.presheaf).stalkSpecializes (specializes_of_eq (e.symm_apply_apply x)) ≫
    A.ringed.presheaf.stalkPushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) (e x)

theorem transportStalkMap_germ (x : TopCat.of X)
    (W : Opens (TopCat.of X)) (hx : x ∈ W) (s) :
    (transportStalkMap A e x).hom
      (((TopCat.Presheaf.pushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
        A.ringed.presheaf).germ W x hx s) =
      A.ringed.presheaf.germ ((Opens.map (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj W) (e x)
        (show e.symm (e x) ∈ W by rw [e.symm_apply_apply]; exact hx) s := by
  have h1 := congrArg (fun g => g.hom s) (TopCat.Presheaf.germ_stalkSpecializes
    ((TopCat.Presheaf.pushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
      A.ringed.presheaf) hx (specializes_of_eq (e.symm_apply_apply x)))
  have h2 := congrArg (fun g => g.hom s) (TopCat.Presheaf.stalkPushforward_germ CommRingCat
    (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) A.ringed.presheaf W (e x)
    (show e.symm (e x) ∈ W by rw [e.symm_apply_apply]; exact hx))
  exact (congrArg (A.ringed.presheaf.stalkPushforward CommRingCat
    (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) (e x)).hom h1).trans h2

end Transport

/-- Transport of an evaluated space along a homeomorphism. -/
def transportEvaluated (A : EvaluatedSpace) {X : Type} [TopologicalSpace X] (e : X ≃ₜ A.Space) : EvaluatedSpace where
  ringed :=
    { carrier := TopCat.of X
      presheaf := (TopCat.Presheaf.pushforward CommRingCat (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj A.ringed.presheaf
      IsSheaf := TopCat.Sheaf.pushforward_sheaf_of_sheaf _ A.ringed.IsSheaf
      isLocalRing := fun x => by
        obtain ⟨y, rfl⟩ : ∃ y, e.symm y = x := ⟨e x, e.symm_apply_apply x⟩
        have hi := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
          (f := TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) e.symm.isInducing A.ringed.presheaf y
        let g := (asIso (A.ringed.presheaf.stalkPushforward CommRingCat
          (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) y)).commRingCatIsoToRingEquiv
        have : Nontrivial (((TopCat.Presheaf.pushforward CommRingCat
            (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj A.ringed.presheaf).stalk
            ((TopCat.ofHom ⟨e.symm,e.symm.continuous⟩) y)) :=
          g.symm.injective.nontrivial
        exact IsLocalRing.of_surjective' g.symm.toRingHom g.symm.surjective }
  evaluate x := (A.evaluate (e x)).comp (transportStalkMap A e x).hom

theorem transport_preimage_eq (A : EvaluatedSpace) {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ A.Space) (V : Opens A.Space) :
    (Opens.map (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
      ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of X) (Y := A.Space) e).hom).obj V) = V := by
  ext a
  show e (e.symm a) ∈ V ↔ a ∈ V
  rw [e.apply_symm_apply]

/-- A transported evaluated space is isomorphic to the original one. -/
def transportEvaluatedIso (A : EvaluatedSpace) {X : Type} [TopologicalSpace X] (e : X ≃ₜ A.Space) :
    EvaluatedIso (transportEvaluated A e) A :=
  EvaluatedIso.ofSections (transportEvaluated A e) A e
    (fun V => A.ringed.presheaf.mapIso (eqToIso (congrArg op (transport_preimage_eq A e V).symm)))
    (fun {V W} i => by
      simp only [Functor.mapIso_hom, eqToIso.hom]
      show _ = _ ≫ A.ringed.presheaf.map _
      rw [← Functor.map_comp]
      exact (A.ringed.presheaf.map_comp _ _).symm.trans
        (congrArg A.ringed.presheaf.map (Subsingleton.elim _ _)))
    (fun V x hx s => by
      have h := transportStalkMap_germ A e x
        ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of X) (Y := A.Space) e).hom).obj V) hx
        ((A.ringed.presheaf.mapIso
          (eqToIso (congrArg op (transport_preimage_eq A e V).symm))).hom s)
      refine (congrArg (A.evaluate (e x)) h).trans (congrArg (A.evaluate (e x)) ?_)
      have hle : (Opens.map (TopCat.ofHom ⟨e.symm,e.symm.continuous⟩)).obj
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of X) (Y := A.Space) e).hom).obj V) ≤ V :=
        le_of_eq (transport_preimage_eq A e V)
      have hm : (A.ringed.presheaf.mapIso
          (eqToIso (congrArg op (transport_preimage_eq A e V).symm))).hom =
          A.ringed.presheaf.map (homOfLE hle).op := congrArg A.ringed.presheaf.map (Subsingleton.elim _ _)
      rw [hm]
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _)

theorem transportEvaluatedIso_base (A : EvaluatedSpace) {X : Type} [TopologicalSpace X] (e : X ≃ₜ A.Space) (x : X) :
    (transportEvaluatedIso A e).iso.hom.base x = e x := rfl

/-- Reduced complex analytic spaces: Hausdorff, second countable, and locally isomorphic to zero
sets of holomorphic functions with their reduced structure. -/
def IsReducedAnalytic (A : EvaluatedSpace) : Prop :=
  T2Space A.Space ∧ SecondCountableTopology A.Space ∧
  ∀ x : A.Space, ∃ U : Opens A.Space, x ∈ U ∧ ∃ Z : ZeroModel,
    Nonempty (EvaluatedIso (A.restrict U) (evaluatedSubset Z.support))

/-- `x` is a smooth point of dimension `d`. -/
def Smooth (A : EvaluatedSpace) (d : ℕ) (x : A.Space) : Prop :=
  ∃ U : Opens A.Space, x ∈ U ∧ ∃ Ω : Opens (Fin d → ℂ),
    Nonempty (EvaluatedIso (A.restrict U) (evaluatedSubset (Ω : Set (Fin d → ℂ))))

/-- The points which are smooth of no dimension. -/
def singularLocus (A : EvaluatedSpace) : Set A.Space := {x | ∀ d : ℕ, ¬ Smooth A d x}

/-- Isomorphic germs of evaluated spaces at given points. -/
def PointedGermIso (A B : EvaluatedSpace) (a : A.Space) (b : B.Space) : Prop :=
  ∃ U : Opens A.Space, ∃ V : Opens B.Space, ∃ ha : a ∈ U, ∃ hb : b ∈ V,
    ∃ e : EvaluatedIso (A.restrict U) (B.restrict V), e.iso.hom.base ⟨a,ha⟩ = ⟨b,hb⟩

section Values

theorem EvaluatedIso.hom_value {A B : EvaluatedSpace} (e : EvaluatedIso A B) (V : Opens B.Space)
    (x : A.Space) (hx : e.iso.hom.base x ∈ V) (s : B.ringed.presheaf.obj (op V)) :
    A.evaluate x (A.ringed.presheaf.germ ((Opens.map e.iso.hom.base).obj V) x hx
      (e.iso.hom.c.app (op V) s)) = B.evaluate (e.iso.hom.base x) (B.ringed.presheaf.germ V _ hx s) := by
  rw [← AlgebraicGeometry.LocallyRingedSpace.stalkMap_germ_apply]
  exact e.evaluation_hom x _

theorem EvaluatedIso.inv_value {A B : EvaluatedSpace} (e : EvaluatedIso A B) (V : Opens A.Space)
    (y : B.Space) (hy : e.iso.inv.base y ∈ V) (s : A.ringed.presheaf.obj (op V)) :
    B.evaluate y (B.ringed.presheaf.germ ((Opens.map e.iso.inv.base).obj V) y hy
      (e.iso.inv.c.app (op V) s)) = A.evaluate (e.iso.inv.base y) (A.ringed.presheaf.germ V _ hy s) := by
  rw [← AlgebraicGeometry.LocallyRingedSpace.stalkMap_germ_apply]
  exact e.evaluation_inv y _

theorem EvaluatedSpace.restrict_evaluate_germ (A : EvaluatedSpace) (U : Opens A.Space)
    (W : Opens (A.restrict U).Space) (y : (A.restrict U).Space) (hy : y ∈ W)
    (t : (A.restrict U).ringed.presheaf.obj (op W)) :
    (A.restrict U).evaluate y ((A.restrict U).ringed.presheaf.germ W y hy t) =
      A.evaluate y.val (A.ringed.presheaf.germ
        ((U.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap.functor.obj W) y.val
        ⟨y, hy, rfl⟩ t) :=
  congrArg (A.evaluate y.val) (AlgebraicGeometry.LocallyRingedSpace.restrictStalkIso_hom_eq_germ_apply
    A.ringed (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    U.isOpen.isOpenEmbedding_subtypeVal W y hy t)

/-- A coordinate function as a section. -/
def coordSection {m : ℕ} (Z : Set (Fin m → ℂ)) (W : Opens Z) (i : Fin m) : sectionRing Z W :=
  ⟨fun z => z.val.val i, fun _ => ⟨univ, isOpen_univ, mem_univ _, fun v => v i,
    (contDiff_apply ℂ ℂ i).contDiffOn, fun _ _ => rfl⟩⟩

end Values

theorem smoothTangent (n d : ℕ) (Z : Set (Fin n → ℂ)) (x : Z)
    (hs : Smooth (evaluatedSubset Z) d x) :
    ∃ U : Opens Z, ∃ hx : x ∈ U, ∃ Ω : Opens (Fin d → ℂ),
    ∃ e : EvaluatedIso ((evaluatedSubset Z).restrict U) (evaluatedSubset (Ω : Set (Fin d → ℂ))),
    ∃ φ : (Fin d → ℂ) → (Fin n → ℂ),
      (∀ y : Ω, φ y.val = (e.iso.inv.base y).val.val) ∧
      ContDiffOn ℂ 1 φ Ω ∧
      let p := (e.iso.hom.base ⟨x,hx⟩).val
      Injective (fderiv ℂ φ p) ∧
      Module.finrank ℂ (LinearMap.range (fderiv ℂ φ p).toLinearMap) = d ∧
      ∀ γ : ℂ → (Fin n → ℂ), ContDiffAt ℂ 1 γ 0 → γ 0 = x.val →
        (∀ᶠ t in nhds (0 : ℂ), γ t ∈ Z) →
        fderiv ℂ γ 0 1 ∈ LinearMap.range (fderiv ℂ φ p).toLinearMap := by
  classical
  obtain ⟨U, hxU, Ω, ⟨e⟩⟩ := hs
  let A := (evaluatedSubset Z).restrict U
  let B := evaluatedSubset (Ω : Set (Fin d → ℂ))
  let FU : Opens A.Space ⥤ Opens (evaluatedSubset Z).Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (U.isOpen.isOpenEmbedding_subtypeVal (X := (evaluatedSubset Z).Space)).isOpenMap
  -- the coordinates of `Z`, read on `Ω`
  let tI : Fin n → sectionRing (Ω : Set (Fin d → ℂ)) ((Opens.map e.iso.inv.base).obj ⊤) :=
    fun i => by exact e.iso.inv.c.app (op ⊤) (coordSection Z (FU.obj ⊤) i)
  have hvalI : ∀ (y : B.Space) (i : Fin n),
      (tI i).val ⟨y, trivial⟩ = (e.iso.inv.base y).val.val i := fun y i => by
    have h1 := e.inv_value ⊤ y trivial (coordSection Z (FU.obj ⊤) i)
    have h2 := evaluateStalk_germ (Ω : Set (Fin d → ℂ)) ((Opens.map e.iso.inv.base).obj ⊤)
      ⟨y, trivial⟩ (tI i)
    have h3 := (evaluatedSubset Z).restrict_evaluate_germ U ⊤ (e.iso.inv.base y) trivial
      (coordSection Z (FU.obj ⊤) i)
    have h4 := evaluateStalk_germ Z (FU.obj ⊤) ⟨(e.iso.inv.base y).val, ⟨_, trivial, rfl⟩⟩
      (coordSection Z (FU.obj ⊤) i)
    exact h2.symm.trans (h1.trans (h3.trans h4))
  -- the coordinates of `Ω`, read on `U`
  let sJ : Fin d → sectionRing Z (FU.obj ((Opens.map e.iso.hom.base).obj ⊤)) :=
    fun j => by exact e.iso.hom.c.app (op ⊤) (coordSection (Ω : Set (Fin d → ℂ)) ⊤ j)
  have hvalJ : ∀ (z : A.Space) (j : Fin d),
      (sJ j).val ⟨z.val, ⟨z, trivial, rfl⟩⟩ = (e.iso.hom.base z).val j := fun z j => by
    have h1 := e.hom_value ⊤ z trivial (coordSection (Ω : Set (Fin d → ℂ)) ⊤ j)
    have h2 := (evaluatedSubset Z).restrict_evaluate_germ U ((Opens.map e.iso.hom.base).obj ⊤) z
      trivial (sJ j)
    have h3 := evaluateStalk_germ Z (FU.obj ((Opens.map e.iso.hom.base).obj ⊤))
      ⟨z.val, ⟨z, trivial, rfl⟩⟩ (sJ j)
    have h4 := evaluateStalk_germ (Ω : Set (Fin d → ℂ)) ⊤ ⟨e.iso.hom.base z, trivial⟩
      (coordSection (Ω : Set (Fin d → ℂ)) ⊤ j)
    exact h3.symm.trans (h2.symm.trans (h1.trans h4))
  -- a holomorphic left inverse of the parametrization near `x`
  choose W hW hxW g hg hge using fun j => (sJ j).property ⟨x, ⟨⟨x, hxU⟩, trivial, rfl⟩⟩
  let Wall : Set (Fin n → ℂ) := ⋂ j, W j
  have hWall : IsOpen Wall := isOpen_iInter_of_finite hW
  have hxWall : x.val ∈ Wall := mem_iInter.2 hxW
  let G : (Fin n → ℂ) → (Fin d → ℂ) := fun z j => g j z
  have hG : ContDiffOn ℂ 1 G Wall := contDiffOn_pi.2 fun j => (hg j).mono (iInter_subset _ j)
  have hP : ∀ z : A.Space, z.val.val ∈ Wall → G z.val.val = (e.iso.hom.base z).val := fun z hz =>
    funext fun j => (hge j ⟨z.val, ⟨z, trivial, rfl⟩⟩ (mem_iInter.1 hz j)).trans (hvalJ z j)
  -- the parametrization
  let φ : (Fin d → ℂ) → (Fin n → ℂ) := fun w =>
    if h : w ∈ Ω then (e.iso.inv.base ⟨w, h⟩).val.val else 0
  have hφ : ∀ y : B.Space, φ y.val = (e.iso.inv.base y).val.val := fun y => by
    show (if h : y.val ∈ Ω then (e.iso.inv.base ⟨y.val, h⟩).val.val else 0) = _
    rw [dif_pos (show y.val ∈ Ω from y.property)]
    rfl
  have hφc : ContDiffOn ℂ 1 φ Ω := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    rw [contDiffAt_pi]
    intro i
    obtain ⟨W', hW', hwW', h', hh', he'⟩ := (tI i).property ⟨⟨w, hw⟩, trivial⟩
    have hev : h' =ᶠ[𝓝 w] fun w' => φ w' i := by
      filter_upwards [(Ω.isOpen.inter hW').mem_nhds ⟨hw, hwW'⟩] with w' hw'
      exact (he' ⟨⟨w', hw'.1⟩, trivial⟩ hw'.2).trans ((hvalI ⟨w', hw'.1⟩ i).trans
        (congrFun (hφ ⟨w', hw'.1⟩) i).symm)
    exact (hh'.contDiffAt (hW'.mem_nhds hwW')).congr_of_eventuallyEq hev.symm
  have hφG : ∀ z : A.Space, φ (e.iso.hom.base z).val = z.val.val := fun z => by
    rw [hφ]
    simp
  have hhi : ∀ y, e.iso.hom.base (e.iso.inv.base y) = y := fun y => by simp
  refine ⟨U, hxU, Ω, e, φ, hφ, hφc, ?_⟩
  intro p
  have hp : p ∈ Ω := (e.iso.hom.base ⟨x, hxU⟩).property
  have hφp : φ p = x.val := hφG ⟨x, hxU⟩
  have hφd : DifferentiableAt ℂ φ p :=
    (hφc.contDiffAt (Ω.isOpen.mem_nhds hp)).differentiableAt one_ne_zero
  have hGd : ∀ z ∈ Wall, DifferentiableAt ℂ G z := fun z hz =>
    (hG.contDiffAt (hWall.mem_nhds hz)).differentiableAt one_ne_zero
  have hφW : φ p ∈ Wall := by rw [hφp]; exact hxWall
  have hGφ : G ∘ φ =ᶠ[𝓝 p] id := by
    filter_upwards [Ω.isOpen.mem_nhds hp, hφd.continuousAt.preimage_mem_nhds
      (hWall.mem_nhds hφW)] with w hw hw'
    have hw2 : (e.iso.inv.base ⟨w, hw⟩).val.val ∈ Wall := by
      rw [← hφ ⟨w, hw⟩]; exact hw'
    have h1 := hP (e.iso.inv.base ⟨w, hw⟩) hw2
    show G (φ w) = w
    rw [hφ ⟨w, hw⟩, h1]
    exact congrArg Subtype.val (hhi ⟨w, hw⟩)
  have hcomp : (fderiv ℂ G (φ p)).comp (fderiv ℂ φ p) = ContinuousLinearMap.id ℂ _ := by
    rw [← fderiv_comp p (hGd _ hφW) hφd, hGφ.fderiv_eq, fderiv_id]
  have hinj : Injective (fderiv ℂ φ p) := fun u v huv => by
    have h1 := DFunLike.congr_fun hcomp u
    have h2 := DFunLike.congr_fun hcomp v
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_id', id_eq] at h1 h2
    rw [← h1, ← h2, huv]
  refine ⟨hinj, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    simp
  · intro γ hγ hγ0 hγZ
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 U.isOpen
    have hxO : x.val ∈ O := by
      have : x ∈ Subtype.val ⁻¹' O := (Set.ext_iff.1 hOU x).2 hxU
      exact this
    have hγ0' : γ 0 ∈ O ∩ Wall := by rw [hγ0]; exact ⟨hxO, hxWall⟩
    have hev : γ =ᶠ[𝓝 0] φ ∘ (G ∘ γ) := by
      filter_upwards [hγZ, hγ.continuousAt.preimage_mem_nhds ((hO.inter hWall).mem_nhds hγ0')]
        with t ht ht'
      have hzU : (⟨γ t, ht⟩ : Z) ∈ U := by
        exact (Set.ext_iff.1 hOU _).1 ht'.1
      let z : A.Space := ⟨⟨γ t, ht⟩, hzU⟩
      have h1 := hP z ht'.2
      show γ t = φ (G (γ t))
      rw [show G (γ t) = (e.iso.hom.base z).val from h1, hφG z]
    have hG0 : (G ∘ γ) 0 = p := by
      show G (γ 0) = p
      rw [hγ0]; exact hP ⟨x, hxU⟩ hxWall
    have hGγd : DifferentiableAt ℂ (G ∘ γ) 0 :=
      (hGd _ (hγ0 ▸ hxWall)).comp 0 (hγ.differentiableAt one_ne_zero)
    have hφd' : DifferentiableAt ℂ φ ((G ∘ γ) 0) := by rw [hG0]; exact hφd
    rw [hev.fderiv_eq, fderiv_comp 0 hφd' hGγd, hG0]
    exact ⟨fderiv ℂ (G ∘ γ) 0 1, rfl⟩

section FunctionModels

/-- A description of the sections of an evaluated space as functions: an injective ring
homomorphism to functions on each open set, compatible with restriction and with evaluation of
germs. -/
structure FunctionModel (A : EvaluatedSpace) where
  val : ∀ V : Opens A.Space, A.ringed.presheaf.obj (op V) →+* (V → ℂ)
  injective : ∀ V, Injective (val V)
  restrict : ∀ {V W : Opens A.Space} (i : W ⟶ V) (s : A.ringed.presheaf.obj (op V)),
    val W (A.ringed.presheaf.map i.op s) = fun x => val V s ⟨x.val, i.le x.property⟩
  evaluate : ∀ (V : Opens A.Space) (x : A.Space) (hx : x ∈ V) (s : A.ringed.presheaf.obj (op V)),
    A.evaluate x (A.ringed.presheaf.germ V x hx s) = val V s ⟨x, hx⟩

/-- Sections of `evaluatedSubset Z` are functions. -/
def subsetModel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z : Set E) :
    FunctionModel (evaluatedSubset Z) where
  val V := (sectionRing Z V).subtype
  injective V := Subtype.val_injective
  restrict _ _ := rfl
  evaluate V x hx s := evaluateStalk_germ Z V ⟨x, hx⟩ s

/-- Sections of a complex manifold are functions. -/
def manifoldModel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] (a : Atlas E M) : FunctionModel (manifoldEvaluated a) where
  val V := by
    letI := a.charts
    exact { toFun := fun s => s.1
            map_one' := rfl
            map_mul' := (fun _ _ => rfl)
            map_zero' := rfl
            map_add' := (fun _ _ => rfl) }
  injective V := fun _ _ h => Subtype.ext h
  restrict _ _ := rfl
  evaluate V x hx s := by exact manifoldEvaluated_germ a V x hx s

/-- Sections of a restriction are functions, given a function model of the original space. -/
def restrictModel {A : EvaluatedSpace} (m : FunctionModel A) (U : Opens A.Space) :
    FunctionModel (A.restrict U) where
  val W :=
    { toFun := fun s y => m.val ((U.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap.functor.obj W) s
        ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
      map_one' := by funext y; exact congrFun (map_one (m.val _)) _
      map_mul' := fun s t => by funext y; exact congrFun (map_mul (m.val _) s t) _
      map_zero' := by funext y; exact congrFun (map_zero (m.val _)) _
      map_add' := fun s t => by funext y; exact congrFun (map_add (m.val _) s t) _ }
  injective W := by
    intro s t hst
    apply m.injective
    funext z
    obtain ⟨y, hy, hyz⟩ := z.property
    have := congrFun hst ⟨y, hy⟩
    have hz : z = ⟨y.val, ⟨y, hy, rfl⟩⟩ := Subtype.ext hyz.symm
    rw [hz]
    exact this
  restrict {V W} i s := by
    funext y
    exact congrFun (m.restrict ((U.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap.functor.map i) s)
      ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
  evaluate W y hy s :=
    ((A.restrict_evaluate_germ U W y hy s).trans
      (m.evaluate ((U.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap.functor.obj W)
        y.val ⟨y, hy, rfl⟩ s))

end FunctionModels

section OfModels

variable {A B : EvaluatedSpace} (mA : FunctionModel A) (mB : FunctionModel B)

section Pullback

variable (F : A.Space ⟶ B.Space)
  (hBA : ∀ (V : Opens B.Space) (s : B.ringed.presheaf.obj (op V)),
    ∃ t : A.ringed.presheaf.obj (op ((Opens.map F).obj V)),
      mA.val _ t = fun y => mB.val V s ⟨F y.val, y.property⟩)

/-- Pullback of sections along `F`, read through the function models. -/
def modelPullback (V : Opens B.Space) :
    B.ringed.presheaf.obj (op V) →+* A.ringed.presheaf.obj (op ((Opens.map F).obj V)) where
  toFun s := Classical.choose (hBA V s)
  map_one' := mA.injective _ (by
    rw [Classical.choose_spec (hBA V 1), map_one, map_one]; rfl)
  map_mul' s t := mA.injective _ (by
    rw [Classical.choose_spec (hBA V (s * t)), map_mul, map_mul, Classical.choose_spec (hBA V s),
      Classical.choose_spec (hBA V t)]; rfl)
  map_zero' := mA.injective _ (by
    rw [Classical.choose_spec (hBA V 0), map_zero, map_zero]; rfl)
  map_add' s t := mA.injective _ (by
    rw [Classical.choose_spec (hBA V (s + t)), map_add, map_add, Classical.choose_spec (hBA V s),
      Classical.choose_spec (hBA V t)]; rfl)

theorem modelPullback_val (V : Opens B.Space) (s : B.ringed.presheaf.obj (op V)) :
    mA.val _ (modelPullback mA mB F hBA V s) = fun y => mB.val V s ⟨F y.val, y.property⟩ :=
  Classical.choose_spec (hBA V s)

theorem modelPullback_naturality {V W : Opens B.Space} (i : W ⟶ V) (s : B.ringed.presheaf.obj (op V)) :
    modelPullback mA mB F hBA W (B.ringed.presheaf.map i.op s) =
      A.ringed.presheaf.map ((Opens.map F).map i).op (modelPullback mA mB F hBA V s) := by
  apply mA.injective
  rw [modelPullback_val, mA.restrict, modelPullback_val, mB.restrict]

theorem modelPullback_evaluate (V : Opens B.Space) (x : A.Space) (hx : F x ∈ V)
    (s : B.ringed.presheaf.obj (op V)) :
    A.evaluate x (A.ringed.presheaf.germ _ x hx (modelPullback mA mB F hBA V s)) =
      B.evaluate (F x) (B.ringed.presheaf.germ V (F x) hx s) := by
  have h1 := mA.evaluate _ x hx (modelPullback mA mB F hBA V s)
  rw [modelPullback_val] at h1
  exact h1.trans (mB.evaluate V (F x) hx s).symm

end Pullback

section Iso

variable (h : A.Space ≃ₜ B.Space)
  (hBA : ∀ (V : Opens B.Space) (s : B.ringed.presheaf.obj (op V)),
    ∃ t : A.ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo h).hom).obj V)),
      mA.val _ t = fun y => mB.val V s ⟨(TopCat.isoOfHomeo h).hom y.val, y.property⟩)
  (hAB : ∀ (V : Opens B.Space) (t : A.ringed.presheaf.obj (op ((Opens.map (TopCat.isoOfHomeo h).hom).obj V))),
    ∃ s : B.ringed.presheaf.obj (op V),
      mA.val _ t = fun y => mB.val V s ⟨(TopCat.isoOfHomeo h).hom y.val, y.property⟩)

include hAB in
theorem modelPullback_bijective (V : Opens B.Space) :
    Bijective (modelPullback mA mB (TopCat.isoOfHomeo h).hom hBA V) := by
  constructor
  · intro s t hst
    have h1 := congrArg (mA.val _) hst
    rw [modelPullback_val, modelPullback_val] at h1
    apply mB.injective
    funext z
    have hm : h.symm z.val ∈ (Opens.map (TopCat.isoOfHomeo h).hom).obj V := by
      show h (h.symm z.val) ∈ V
      rw [h.apply_symm_apply]; exact z.property
    have := congrFun h1 ⟨h.symm z.val, hm⟩
    have hz : (⟨(TopCat.isoOfHomeo h).hom (h.symm z.val), hm⟩ : V) = z :=
      Subtype.ext (h.apply_symm_apply z.val)
    rw [hz] at this
    exact this
  · intro t
    obtain ⟨s, hs⟩ := hAB V t
    exact ⟨s, mA.injective _ ((modelPullback_val mA mB _ hBA V s).trans hs.symm)⟩

include hAB in
/-- An isomorphism of evaluated spaces from a homeomorphism under which the sections, read as
functions, correspond. -/
def EvaluatedIso.ofModels : EvaluatedIso A B :=
  EvaluatedIso.ofSections A B h
    (fun V => (RingEquiv.ofBijective (modelPullback mA mB (TopCat.isoOfHomeo h).hom hBA V)
      (modelPullback_bijective mA mB h hBA hAB V)).toCommRingCatIso)
    (fun {V W} i => by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      exact modelPullback_naturality mA mB _ hBA i s)
    (fun V x hx s => modelPullback_evaluate mA mB _ hBA V x hx s)

theorem EvaluatedIso.ofModels_base (x : A.Space) :
    (EvaluatedIso.ofModels mA mB h hBA hAB).iso.hom.base x = h x := rfl

end Iso

section Map

variable (F : A.Space ⟶ B.Space)
  (hBA : ∀ (V : Opens B.Space) (s : B.ringed.presheaf.obj (op V)),
    ∃ t : A.ringed.presheaf.obj (op ((Opens.map F).obj V)),
      mA.val _ t = fun y => mB.val V s ⟨F y.val, y.property⟩)
  (hunit : ∀ (y : B.Space) (a : B.ringed.presheaf.stalk y), B.evaluate y a ≠ 0 → IsUnit a)

include hunit in
/-- A morphism of evaluated spaces from a continuous map pulling sections back to sections, when
germs with nonzero value are units in the target. -/
def EvaluatedMap.ofModels : EvaluatedMap A B :=
  let c : B.ringed.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat F).obj A.ringed.presheaf :=
    { app := fun V => CommRingCat.ofHom (modelPullback mA mB F hBA V.unop)
      naturality := fun {V W} i => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        exact modelPullback_naturality mA mB F hBA i.unop s }
  have hev : ∀ (x : A.Space) (a : B.ringed.presheaf.stalk (F x)),
      A.evaluate x ((AlgebraicGeometry.PresheafedSpace.Hom.stalkMap
        (X := A.ringed.toPresheafedSpace) (Y := B.ringed.toPresheafedSpace) ⟨F, c⟩ x) a) =
        B.evaluate (F x) a := fun x a => by
    obtain ⟨V, hV, s, rfl⟩ := B.ringed.presheaf.exists_germ_eq a
    exact (congrArg (A.evaluate x)
      (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply _ V x hV s)).trans
      (modelPullback_evaluate mA mB F hBA V x hV s)
  { map := ⟨⟨F, c⟩, fun x => ⟨fun a ha => by
      apply hunit
      rw [← hev x a]
      exact (ha.map (A.evaluate x)).ne_zero⟩⟩
    evaluation := hev }

theorem EvaluatedMap.ofModels_base (x : A.Space) :
    (EvaluatedMap.ofModels mA mB F hBA hunit).map.base x = F x := rfl

end Map

end OfModels

end ComplexGeometry.ReducedAnalytic

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2

/-- `2 × 2` complex matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The node `det A = 0`. -/
abbrev Node := {A : Mat // A.det = 0}

/-- The node with its reduced structure. -/
def nodeEvaluated : ReducedAnalytic.EvaluatedSpace := ReducedAnalytic.evaluatedSubset {A : Mat | A.det = 0}

theorem mem_south_submodule_iff (z : ℂ) (v : Fin 2 → ℂ) :
    v ∈ (projectiveSouth z).submodule ↔ v 1 = z * v 0 := by
  constructor
  · intro hv
    rw [eq_of_mem_projectiveSouth z v hv]
    simp [mul_comm]
  · intro hv
    have : v = v 0 • ![1, z] := by
      funext i; fin_cases i <;> simp [hv, mul_comm]
    rw [this]
    exact mem_projectiveSouth_submodule z (v 0)

theorem mem_north_submodule_iff (w : ℂ) (v : Fin 2 → ℂ) :
    v ∈ (projectiveNorth w).submodule ↔ v 0 = w * v 1 := by
  constructor
  · intro hv
    rw [eq_of_mem_projectiveNorth w v hv]
    simp [mul_comm]
  · intro hv
    have : v = v 1 • ![w, 1] := by
      funext i; fin_cases i <;> simp [hv, mul_comm]
    rw [this]
    exact mem_projectiveNorth_submodule w (v 1)

theorem isClosed_lineIncidence : IsClosed {p : Line × (Fin 2 → ℂ) | p.2 ∈ p.1.submodule} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  rcases mem_range_projectiveNorth_or_south p.1 with hN | hS
  · refine ⟨{q | q.1 ∈ range projectiveNorth ∧ q.2 0 - northChart q.1 * q.2 1 ≠ 0}, ?_, ?_, ?_⟩
    · rintro q ⟨hq, hq'⟩ hmem
      have hmem : q.2 ∈ q.1.submodule := hmem
      rw [← northChart_north_of_mem hq] at hmem
      exact hq' (sub_eq_zero.2 ((mem_north_submodule_iff _ _).1 hmem))
    · have hc : ContinuousOn (fun q : Line × (Fin 2 → ℂ) => q.2 0 - northChart q.1 * q.2 1)
          (Prod.fst ⁻¹' range projectiveNorth) :=
        (continuous_apply 0 |>.comp continuous_snd).continuousOn.sub
          ((continuousOn_northChart.comp continuous_fst.continuousOn (fun _ h => h)).mul
            (continuous_apply 1 |>.comp continuous_snd).continuousOn)
      exact hc.isOpen_inter_preimage (isOpen_range_projectiveNorth.preimage continuous_fst)
        isOpen_compl_singleton
    · refine ⟨hN, fun h => hp ?_⟩
      show p.2 ∈ p.1.submodule
      rw [← northChart_north_of_mem hN, mem_north_submodule_iff]
      exact sub_eq_zero.1 h
  · refine ⟨{q | q.1 ∈ range projectiveSouth ∧ q.2 1 - southChart q.1 * q.2 0 ≠ 0}, ?_, ?_, ?_⟩
    · rintro q ⟨hq, hq'⟩ hmem
      have hmem : q.2 ∈ q.1.submodule := hmem
      rw [← southChart_south_of_mem hq] at hmem
      exact hq' (sub_eq_zero.2 ((mem_south_submodule_iff _ _).1 hmem))
    · have hc : ContinuousOn (fun q : Line × (Fin 2 → ℂ) => q.2 1 - southChart q.1 * q.2 0)
          (Prod.fst ⁻¹' range projectiveSouth) :=
        (continuous_apply 1 |>.comp continuous_snd).continuousOn.sub
          ((continuousOn_southChart.comp continuous_fst.continuousOn (fun _ h => h)).mul
            (continuous_apply 0 |>.comp continuous_snd).continuousOn)
      exact hc.isOpen_inter_preimage (isOpen_range_projectiveSouth.preimage continuous_fst)
        isOpen_compl_singleton
    · refine ⟨hS, fun h => hp ?_⟩
      show p.2 ∈ p.1.submodule
      rw [← southChart_south_of_mem hS, mem_south_submodule_iff]
      exact sub_eq_zero.1 h

theorem range_toLin'_le_iff (A : Mat) (l : Line) :
    LinearMap.range (Matrix.toLin' A) ≤ l.submodule ↔ ∀ j : Fin 2, A.col j ∈ l.submodule := by
  constructor
  · intro h j
    have := h ⟨Pi.single j 1, rfl⟩
    rwa [Matrix.toLin'_apply, Matrix.mulVec_single_one] at this
  · rintro h _ ⟨v, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_eq_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [op_smul_eq_smul]; exact Submodule.smul_mem _ _ (h j)

/-- Matrices with values in a line. -/
abbrev ColumnIncidence := {p : Node × Line // LinearMap.range (Matrix.toLin' p.1.val) ≤ p.2.submodule}

theorem columnIncidence_closed :
    IsClosed {p : Node × Line | LinearMap.range (Matrix.toLin' p.1.val) ≤ p.2.submodule} := by
  have : {p : Node × Line | LinearMap.range (Matrix.toLin' p.1.val) ≤ p.2.submodule} =
      ⋂ j : Fin 2, (fun p : Node × Line => (p.2, p.1.val.col j)) ⁻¹'
        {q : Line × (Fin 2 → ℂ) | q.2 ∈ q.1.submodule} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    exact range_toLin'_le_iff p.1.val p.2
  rw [this]
  refine isClosed_iInter fun j => isClosed_lineIncidence.preimage ?_
  have hcol : Continuous fun A : Mat => A.col j := by
    show Continuous fun A : Mat => fun i => A i j
    exact continuous_pi fun i => continuous_id.matrix_elem i j
  exact continuous_snd.prodMk (hcol.comp (continuous_subtype_val.comp continuous_fst))

end ComplexGeometry.Conifold

namespace ComplexGeometry.ReducedAnalytic
open CategoryTheory Opposite TopologicalSpace

section ManifoldSubsetSections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

/-- Functions on an open subset of `Z ⊆ M` which are locally restrictions of holomorphic functions
on open subsets of `M`. -/
def ManifoldExtendible (a : Atlas E M) (Z : Set M) (U : Opens Z) (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ W : Set M, IsOpen W ∧ x.val.val ∈ W ∧ ∃ h : M → ℂ,
    HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) h W ∧
      ∀ y : U, y.val.val ∈ W → h y.val.val = f y

theorem manifoldExtendible_const (a : Atlas E M) (Z : Set M) (U : Opens Z) (c : ℂ) :
    ManifoldExtendible a Z U (fun _ => c) := fun _ =>
  ⟨univ, isOpen_univ, mem_univ _, fun _ => c, by
    letI := a.charts; exact contMDiffOn_const, fun _ _ => rfl⟩

theorem manifoldExtendible_add (a : Atlas E M) (Z : Set M) (U : Opens Z) {f g : U → ℂ}
    (hf : ManifoldExtendible a Z U f) (hg : ManifoldExtendible a Z U g) :
    ManifoldExtendible a Z U (f + g) := fun x => by
  letI := a.charts
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  obtain ⟨W₂, hW₂, hx₂, h₂, hh₂, he₂⟩ := hg x
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩, h₁ + h₂, ?_, fun y hy => by
    simp [he₁ y hy.1, he₂ y hy.2]⟩
  exact (show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h₁ W₁ from hh₁).mono inter_subset_left |>.add
    ((show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h₂ W₂ from hh₂).mono inter_subset_right)

theorem manifoldExtendible_mul (a : Atlas E M) (Z : Set M) (U : Opens Z) {f g : U → ℂ}
    (hf : ManifoldExtendible a Z U f) (hg : ManifoldExtendible a Z U g) :
    ManifoldExtendible a Z U (f * g) := fun x => by
  letI := a.charts
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  obtain ⟨W₂, hW₂, hx₂, h₂, hh₂, he₂⟩ := hg x
  refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hx₁, hx₂⟩, h₁ * h₂, ?_, fun y hy => by
    simp [he₁ y hy.1, he₂ y hy.2]⟩
  exact (show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h₁ W₁ from hh₁).mono inter_subset_left |>.mul
    ((show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h₂ W₂ from hh₂).mono inter_subset_right)

theorem manifoldExtendible_neg (a : Atlas E M) (Z : Set M) (U : Opens Z) {f : U → ℂ}
    (hf : ManifoldExtendible a Z U f) : ManifoldExtendible a Z U (-f) := fun x => by
  letI := a.charts
  obtain ⟨W₁, hW₁, hx₁, h₁, hh₁, he₁⟩ := hf x
  exact ⟨W₁, hW₁, hx₁, -h₁, (show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h₁ W₁ from hh₁).neg,
    fun y hy => by simp [he₁ y hy]⟩

theorem manifoldExtendible_restrict (a : Atlas E M) (Z : Set M) {U V : Opens Z} (h : U ≤ V)
    {f : V → ℂ} (hf : ManifoldExtendible a Z V f) :
    ManifoldExtendible a Z U (fun x => f ⟨x.val, h x.property⟩) := fun x => by
  obtain ⟨W, hW, hx, g, hg, he⟩ := hf ⟨x.val, h x.property⟩
  exact ⟨W, hW, hx, g, hg, fun y hy => he ⟨y.val, h y.property⟩ hy⟩

end ManifoldSubsetSections

/-- The ring of locally extendible functions on an open subset of a subset of a complex
manifold. -/
def manifoldSectionRing {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) (U : Opens Z) : Subring (U → ℂ) where
  carrier := {f | ∀ x : U, ∃ W : Set M, IsOpen W ∧ x.val.val ∈ W ∧ ∃ h : M → ℂ,
    HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) h W ∧
      ∀ y : U, y.val.val ∈ W → h y.val.val = f y}
  zero_mem' := manifoldExtendible_const a Z U 0
  one_mem' := manifoldExtendible_const a Z U 1
  add_mem' := manifoldExtendible_add a Z U
  mul_mem' := manifoldExtendible_mul a Z U
  neg_mem' := manifoldExtendible_neg a Z U

/-- Restriction of locally extendible functions. -/
def manifoldRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) {U V : Opens Z} (h : U ≤ V) :
    manifoldSectionRing a Z V →+* manifoldSectionRing a Z U where
  toFun f := ⟨fun x => f.val ⟨x.val,h x.property⟩,manifoldExtendible_restrict a Z h f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The presheaf of locally extendible functions on a subset of a complex manifold. -/
def manifoldSubsetPresheaf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) :
    TopCat.Presheaf CommRingCat (TopCat.of Z) where
  obj U := CommRingCat.of (manifoldSectionRing a Z (unop U))
  map h := CommRingCat.ofHom (manifoldRestrict a Z (leOfHom h.unop))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

section ManifoldSubsetSheaf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]

/-- Local extendibility in a manifold as a local predicate. -/
def manifoldExtendiblePredicate (a : Atlas E M) (Z : Set M) :
    TopCat.LocalPredicate (fun _ : TopCat.of Z => ℂ) where
  pred {U} f := ManifoldExtendible a Z U f
  res {U V} i f hf := manifoldExtendible_restrict a Z (leOfHom i) hf
  locality {U} f hf x := by
    obtain ⟨V, hxV, i, hV⟩ := hf x
    obtain ⟨W, hW, hxW, g, hg, he⟩ := hV ⟨x.val, hxV⟩
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 V.isOpen
    have hxO : x.val.val ∈ O := by
      have : x.val ∈ Subtype.val ⁻¹' O := by rw [hOV]; exact hxV
      exact this
    refine ⟨W ∩ O, hW.inter hO, ⟨hxW, hxO⟩, g, ?_, fun y hy => ?_⟩
    · letI := a.charts
      exact (show ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 g W from hg).mono inter_subset_left
    · have hyV : y.val ∈ (V : Set Z) := by
        rw [← hOV]; exact hy.2
      exact he ⟨y.val, hyV⟩ hy.1

theorem manifoldSubsetPresheaf_isSheaf (a : Atlas E M) (Z : Set M) :
    (manifoldSubsetPresheaf a Z).IsSheaf := by
  show CategoryTheory.Presheaf.IsSheaf _ _
  rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget CommRingCat)]
  exact TopCat.subpresheafToTypes.isSheaf (manifoldExtendiblePredicate a Z)

theorem manifoldSection_ext {a : Atlas E M} {Z : Set M} {U : Opens Z}
    {f g : manifoldSectionRing a Z U} (h : ∀ y, f.val y = g.val y) : f = g :=
  Subtype.ext (funext h)

/-- Evaluation at a point on sections over a neighbourhood. -/
def manifoldEvalSection (a : Atlas E M) (Z : Set M) {U : Opens Z} (x : Z) (hx : x ∈ U) :
    manifoldSectionRing a Z U →+* ℂ where
  toFun f := f.val ⟨x, hx⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The evaluation cocone over the neighbourhoods of `x`. -/
def manifoldEvaluateCocone (a : Atlas E M) (Z : Set M) (x : TopCat.of Z) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙ manifoldSubsetPresheaf a Z) :=
  ⟨CommRingCat.of ℂ, ⟨fun U => CommRingCat.ofHom (manifoldEvalSection a Z x (unop U).2),
    fun _ _ _ => rfl⟩⟩

/-- Evaluation of germs. -/
def manifoldEvaluateStalk (a : Atlas E M) (Z : Set M) (x : TopCat.of Z) :
    (manifoldSubsetPresheaf a Z).stalk x →+* ℂ :=
  (Limits.colimit.desc _ (manifoldEvaluateCocone a Z x)).hom

theorem manifoldEvaluateStalk_germ (a : Atlas E M) (Z : Set M) (U : Opens Z) (x : U)
    (f : manifoldSectionRing a Z U) :
    manifoldEvaluateStalk a Z x.val ((manifoldSubsetPresheaf a Z).germ U x.val x.property f) =
      f.val x := by
  have h : (manifoldSubsetPresheaf a Z).germ U x.val x.property ≫
      Limits.colimit.desc _ (manifoldEvaluateCocone a Z x.val) =
      CommRingCat.ofHom (manifoldEvalSection a Z x.val x.property) := Limits.colimit.ι_desc _ _
  exact congrArg (fun a => a.hom f) h

theorem manifoldEvaluateStalk_isUnit_iff (a : Atlas E M) (Z : Set M) (x : Z)
    (s : (manifoldSubsetPresheaf a Z).stalk x) :
    IsUnit s ↔ manifoldEvaluateStalk a Z x s ≠ 0 := by
  constructor
  · intro hs
    exact (hs.map (manifoldEvaluateStalk a Z x)).ne_zero
  · intro hs
    letI := a.charts
    obtain ⟨U, hxU, f, rfl⟩ := (manifoldSubsetPresheaf a Z).exists_germ_eq s
    have hfx : f.val ⟨x, hxU⟩ ≠ 0 := by
      have := manifoldEvaluateStalk_germ a Z U ⟨x, hxU⟩ f
      rw [← this]; exact hs
    obtain ⟨W, hW, hxW, h, hh, he⟩ := f.property ⟨x, hxU⟩
    have hh' : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h W := hh
    have hO : IsOpen (W ∩ h ⁻¹' {0}ᶜ) :=
      hh'.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
    let V : Opens Z := U ⊓ ⟨Subtype.val ⁻¹' (W ∩ h ⁻¹' {0}ᶜ), hO.preimage continuous_subtype_val⟩
    have hle : V ≤ U := inf_le_left
    have hxV : x ∈ V := ⟨hxU, hxW, by
      show h x.val ≠ 0
      rw [he ⟨x, hxU⟩ hxW]; exact hfx⟩
    have hne : ∀ y : V, f.val ⟨y.val, hle y.property⟩ ≠ 0 := fun y => by
      rw [← he ⟨y.val, hle y.property⟩ y.property.2.1]; exact y.property.2.2
    let g : manifoldSectionRing a Z V := ⟨fun y => (f.val ⟨y.val, hle y.property⟩)⁻¹, fun y => by
      obtain ⟨W', hW', hyW', h', hh₁, he'⟩ := f.property ⟨y.val, hle y.property⟩
      have hh₂ : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) 1 h' W' := hh₁
      have hO' : IsOpen (W' ∩ h' ⁻¹' {0}ᶜ) :=
        hh₂.continuousOn.isOpen_inter_preimage hW' isOpen_compl_singleton
      refine ⟨W' ∩ h' ⁻¹' {0}ᶜ, hO', ⟨hyW', ?_⟩, fun z => (h' z)⁻¹,
        (hh₂.mono inter_subset_left).inv₀ (fun z hz => hz.2), fun y' hy' => ?_⟩
      · show h' y.val.val ≠ 0
        rw [he' _ hyW']; exact hne y
      · show (h' y'.val.val)⁻¹ = (f.val ⟨y'.val, hle y'.property⟩)⁻¹
        rw [he' ⟨y'.val, hle y'.property⟩ hy'.1]⟩
    let f' : manifoldSectionRing a Z V := manifoldRestrict a Z hle f
    have hres : (manifoldSubsetPresheaf a Z).germ U x hxU f =
        (manifoldSubsetPresheaf a Z).germ V x hxV f' :=
      (TopCat.Presheaf.germ_res_apply (manifoldSubsetPresheaf a Z) (homOfLE hle) x hxV f).symm
    have hprod : f' * g = 1 := manifoldSection_ext fun y => mul_inv_cancel₀ (hne y)
    refine IsUnit.of_mul_eq_one ((manifoldSubsetPresheaf a Z).germ V x hxV g) ?_
    rw [hres]
    exact (map_mul (ConcreteCategory.hom ((manifoldSubsetPresheaf a Z).germ V x hxV)) f' g).symm.trans
      ((congrArg (ConcreteCategory.hom ((manifoldSubsetPresheaf a Z).germ V x hxV)) hprod).trans
        (map_one _))

theorem manifoldSubset_localRing (a : Atlas E M) (Z : Set M) (x : Z) :
    IsLocalRing ((manifoldSubsetPresheaf a Z).stalk x) := by
  have hu := manifoldEvaluateStalk_isUnit_iff a Z x
  have : Nontrivial ((manifoldSubsetPresheaf a Z).stalk x) := ⟨⟨0, 1, fun h => by
    have := congrArg (manifoldEvaluateStalk a Z x) h
    simp at this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun s => ?_
  by_cases hs : manifoldEvaluateStalk a Z x s = 0
  · right; rw [hu, map_sub, map_one, hs]; simp
  · left; exact (hu s).2 hs

end ManifoldSubsetSheaf

/-- A subset of a complex manifold with its sheaf of locally extendible functions. -/
def manifoldSubset {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) : EvaluatedSpace where
  ringed :=
    { carrier := TopCat.of Z
      presheaf := manifoldSubsetPresheaf a Z
      IsSheaf := manifoldSubsetPresheaf_isSheaf a Z
      isLocalRing := manifoldSubset_localRing a Z }
  evaluate := manifoldEvaluateStalk a Z

theorem manifoldSubset_evaluateGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) (U : Opens Z) (x : U) (s : manifoldSectionRing a Z U) :
    (manifoldSubset a Z).evaluate x.val ((manifoldSubsetPresheaf a Z).germ U x.val x.property s) = s.val x :=
  manifoldEvaluateStalk_germ a Z U x s

/-- Sections of `manifoldSubset a Z` are functions. -/
def manifoldSubsetModel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (Z : Set M) :
    FunctionModel (manifoldSubset a Z) where
  val V := (manifoldSectionRing a Z V).subtype
  injective V := Subtype.val_injective
  restrict _ _ := rfl
  evaluate V x hx s := manifoldEvaluateStalk_germ a Z V ⟨x, hx⟩ s

end ComplexGeometry.ReducedAnalytic

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2

/-- Matrices of the ambient space with values in a line. -/
abbrev AmbientColumnIncidence := {p : Mat × Line // LinearMap.range (Matrix.toLin' p.1) ≤ p.2.submodule}

/-- The product complex structure on `Mat × ℙ¹`. -/
def ambientIncidenceAtlas : Atlas (Mat × ℂ) (Mat × Line) :=
  ⟨prodChartedSpace Mat Mat ℂ Line, by
    refine @isManifold_of_contDiffOn ℂ _ (Mat × ℂ) _ _ (Mat × ℂ) _ 𝓘(ℂ, Mat × ℂ) 1
      (Mat × Line) _ (prodChartedSpace Mat Mat ℂ Line) (fun e e' he he' => ?_)
    obtain ⟨f, hf, g, hg, rfl⟩ := he
    obtain ⟨f', hf', g', hg', rfl⟩ := he'
    have hf1 : f = OpenPartialHomeomorph.refl Mat := mem_singleton_iff.1 hf
    have hf2 : f' = OpenPartialHomeomorph.refl Mat := mem_singleton_iff.1 hf'
    subst hf1 hf2
    have hgg := (contDiffGroupoid ω 𝓘(ℂ,ℂ)).compatible hg hg'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hgg
    have h1 := hgg.1
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, inter_univ, preimage_id_eq, Function.id_comp, Function.comp_id] at h1
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, inter_univ, preimage_id_eq, Function.id_comp, Function.comp_id]
    have key : ContDiffOn ℂ 1 (fun p : Mat × ℂ => (p.1, (g.symm ≫ₕ g') p.2))
        {p | p.2 ∈ (g.symm ≫ₕ g').source} :=
      contDiffOn_fst.prodMk ((h1.of_le (by exact_mod_cast le_top)).comp contDiffOn_snd
        (fun p hp => hp))
    refine ContDiffOn.congr (key.mono fun p hp => ?_) fun p hp => rfl
    exact ⟨hp.1.2, hp.2.2⟩⟩

/-- The column incidence variety as a reduced subspace of `Mat × ℙ¹`. -/
def ambientIncidenceEvaluated : ReducedAnalytic.EvaluatedSpace :=
  ReducedAnalytic.manifoldSubset ambientIncidenceAtlas
    {p : Mat × Line | LinearMap.range (Matrix.toLin' p.1) ≤ p.2.submodule}

theorem det_eq_zero_of_range_le {A : Mat} {l : Line}
    (h : LinearMap.range (Matrix.toLin' A) ≤ l.submodule) : A.det = 0 := by
  have hc := (range_toLin'_le_iff A l).1 h
  have hl : l.submodule = Submodule.span ℂ {l.rep} := by
    conv_lhs => rw [← projMk_rep l]
    exact Projectivization.submodule_mk _ _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hl ▸ hc 0)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hl ▸ hc 1)
  have h00 : A 0 0 = a * l.rep 0 := by
    have := congrFun ha 0; simp [Matrix.col] at this; exact this.symm
  have h10 : A 1 0 = a * l.rep 1 := by
    have := congrFun ha 1; simp [Matrix.col] at this; exact this.symm
  have h01 : A 0 1 = b * l.rep 0 := by
    have := congrFun hb 0; simp [Matrix.col] at this; exact this.symm
  have h11 : A 1 1 = b * l.rep 1 := by
    have := congrFun hb 1; simp [Matrix.col] at this; exact this.symm
  rw [Matrix.det_fin_two, h00, h10, h01, h11]
  ring

/-- The column incidence variety inside `Node × ℙ¹` and inside `Mat × ℙ¹`. -/
def incidenceCarrierEquiv : ColumnIncidence ≃ₜ AmbientColumnIncidence where
  toFun p := ⟨(p.val.1.val,p.val.2),p.property⟩
  invFun p := ⟨(⟨p.val.1,det_eq_zero_of_range_le p.property⟩,p.val.2),p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2

section MatrixCharts

/-- `Mat` as a chart of itself. -/
@[instance_reducible]
def matSelfCharted :
    @ChartedSpace Mat PseudoMetricSpace.toUniformSpace.toTopologicalSpace Mat
      instTopologicalSpaceMatrix :=
  @chartedSpaceSelf Mat instTopologicalSpaceMatrix

attribute [local instance] matSelfCharted

instance matSelfManifold : IsManifold 𝓘(ℂ, Mat) ω Mat := by
  exact instIsManifoldModelSpace

theorem holOn_ambient_iff (H : Mat × Line → ℂ) (W : Set (Mat × Line)) :
    HolOn ambientIncidenceAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) H W ↔
      ContMDiffOn (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 H W := by
  show (letI := ambientIncidenceAtlas.charts; ContMDiffOn 𝓘(ℂ, Mat × ℂ) 𝓘(ℂ, ℂ) 1 H W) ↔ _
  rw [modelWithCornersSelf_prod]
  exact Iff.rfl

/-- The entries of a matrix as continuous linear maps. -/
def entryCLM (i j : Fin 2) : Mat →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem contDiff_entry (i j : Fin 2) : ContDiff ℂ ⊤ (fun A : Mat => A i j) := (entryCLM i j).contDiff

/-- A matrix from its entries, as a continuous linear map. -/
def ofEntriesCLM : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => Matrix.of f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem contDiff_mat_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : F → Mat}
    (h : ∀ i j, ContDiff ℂ ⊤ (fun x => f x i j)) : ContDiff ℂ ⊤ f := by
  have : f = fun x => ofEntriesCLM (fun i j => f x i j) := rfl
  rw [this]
  exact ofEntriesCLM.contDiff.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j)

theorem southChart_eq_div {l : Line} (hl : l.rep 0 ≠ 0) : southChart l = l.rep 1 / l.rep 0 := by
  have hS : l ∈ range projectiveSouth := (mem_range_projectiveSouth l).2 hl
  have hl' := southChart_south_of_mem hS
  obtain ⟨c, hc, hrep⟩ := rep_projMk (v := ![1, southChart l]) (by simp)
  have : l.rep = c • ![1, southChart l] := by
    conv_lhs => rw [← hl']
    exact hrep
  rw [this]
  simp [hc]

theorem northChart_eq_div {l : Line} (hl : l.rep 1 ≠ 0) : northChart l = l.rep 0 / l.rep 1 := by
  have hN : l ∈ range projectiveNorth := (mem_range_projectiveNorth l).2 hl
  have hl' := northChart_north_of_mem hN
  obtain ⟨c, hc, hrep⟩ := rep_projMk (v := ![northChart l, 1]) (by simp)
  have : l.rep = c • ![northChart l, 1] := by
    conv_lhs => rw [← hl']
    exact hrep
  rw [this]
  simp [hc]

theorem contMDiff_pair {f : (Fin 3 → ℂ) → Mat} (hf : ContDiff ℂ ⊤ f) {g : (Fin 3 → ℂ) → Line}
    (hg : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 g) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1 (fun x => (f x, g x)) :=
  ((hf.of_le le_top).contMDiff).prodMk hg

theorem contMDiff_projectiveSouth_coord :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun x : Fin 3 → ℂ => projectiveSouth (x 0)) :=
  (projectiveLineCharts_standard.2.2.1.of_le (by exact_mod_cast le_top)).comp
    ((contDiff_apply ℂ ℂ (0 : Fin 3)).contMDiff)

theorem contMDiff_projectiveNorth_coord :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun x : Fin 3 → ℂ => projectiveNorth (x 0)) :=
  (projectiveLineCharts_standard.1.of_le (by exact_mod_cast le_top)).comp
    ((contDiff_apply ℂ ℂ (0 : Fin 3)).contMDiff)

theorem contMDiffOn_chartCoords (c : OpenPartialHomeomorph Line ℂ) (hc : c ∈ atlas ℂ Line)
    (i : Fin 2) :
    ContMDiffOn (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1
      (fun p : Mat × Line => ![c p.2, p.1 i 0, p.1 i 1]) (Prod.snd ⁻¹' c.source) := by
  have hc1 : ContMDiffOn (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 (fun p : Mat × Line => c p.2)
      (Prod.snd ⁻¹' c.source) :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := 1)
      (IsManifold.subset_maximalAtlas hc)).comp contMDiff_snd.contMDiffOn (fun _ h => h))
  have he : ∀ k : Fin 2, ContMDiffOn (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1
      (fun p : Mat × Line => p.1 i k) (Prod.snd ⁻¹' c.source) := fun k =>
    (((contDiff_entry i k).of_le le_top).contMDiff.comp contMDiff_fst).contMDiffOn
  refine contMDiffOn_pi_space.2 fun m => ?_
  fin_cases m
  · exact hc1
  · exact he 0
  · exact he 1

end MatrixCharts

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2

/-- The matrix of the first chart. -/
def columnMatrix₀ (x : Fin 3 → ℂ) : Mat := !![x 1,x 2;x 0*x 1,x 0*x 2]

theorem columnMatrix₀_det (x : Fin 3 → ℂ) : (columnMatrix₀ x).det = 0 := by
  rw [Matrix.det_fin_two]; simp [columnMatrix₀]; ring

theorem columnMatrix₀_range (x : Fin 3 → ℂ) :
    LinearMap.range (Matrix.toLin' (columnMatrix₀ x)) ≤ (projectiveSouth (x 0)).submodule := by
  refine (range_toLin'_le_iff _ _).2 fun j => (mem_south_submodule_iff _ _).2 ?_
  fin_cases j <;> simp [columnMatrix₀, Matrix.col]

theorem contDiff_columnMatrix₀ : ContDiff ℂ ⊤ columnMatrix₀ :=
  contDiff_mat_of fun i j => by
    fin_cases i <;> fin_cases j <;> simp [columnMatrix₀] <;> fun_prop

/-- The first chart of the column incidence variety. -/
def columnNorth (x : Fin 3 → ℂ) : ColumnIncidence :=
  ⟨(⟨columnMatrix₀ x,columnMatrix₀_det x⟩,Geometry.Toric.A2.projectiveSouth (x 0)),columnMatrix₀_range x⟩

/-- The open set of the column incidence variety where the line is not vertical. -/
def columnNorthOpen : TopologicalSpace.Opens AmbientColumnIncidence :=
  ⟨{p | p.val.2.rep 0 ≠ 0}, by
    have : {p : AmbientColumnIncidence | p.val.2.rep 0 ≠ 0} =
        (fun p : AmbientColumnIncidence => p.val.2) ⁻¹' range projectiveSouth := by
      ext p; simp only [mem_setOf_eq, mem_preimage, mem_range_projectiveSouth]
    rw [this]
    exact isOpen_range_projectiveSouth.preimage (continuous_snd.comp continuous_subtype_val)⟩

theorem rep_projectiveSouth_zero (z : ℂ) : (projectiveSouth z).rep 0 ≠ 0 :=
  (mem_range_projectiveSouth _).1 ⟨z, rfl⟩

theorem rep_projectiveNorth_one (z : ℂ) : (projectiveNorth z).rep 1 ≠ 0 :=
  (mem_range_projectiveNorth _).1 ⟨z, rfl⟩

theorem columnMatrix₀_eq_of_mem {A : Mat} {l : Line}
    (h : LinearMap.range (Matrix.toLin' A) ≤ l.submodule) (hl : l.rep 0 ≠ 0) :
    columnMatrix₀ ![southChart l, A 0 0, A 0 1] = A ∧
      projectiveSouth (southChart l) = l := by
  have hS : l ∈ range projectiveSouth := (mem_range_projectiveSouth l).2 hl
  have hl' := southChart_south_of_mem hS
  have hc := (range_toLin'_le_iff A l).1 h
  rw [← hl'] at hc
  have h0 := (mem_south_submodule_iff _ _).1 (hc 0)
  have h1 := (mem_south_submodule_iff _ _).1 (hc 1)
  refine ⟨?_, hl'⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [columnMatrix₀, Matrix.col]

/-- The first chart as a homeomorphism onto its open image. -/
def columnNorthHomeo : (Set.univ : Set (Fin 3 → ℂ)) ≃ₜ columnNorthOpen where
  toFun x := ⟨incidenceCarrierEquiv (columnNorth x.val), rep_projectiveSouth_zero (x.val 0)⟩
  invFun p := ⟨![southChart p.val.val.2, p.val.val.1 0 0, p.val.val.1 0 1], mem_univ _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [columnNorth, incidenceCarrierEquiv, columnMatrix₀,
      southChart_projectiveSouth]
  right_inv p := by
    have h := columnMatrix₀_eq_of_mem p.val.property p.property
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext h.1 h.2
  continuous_toFun := by
    have hN : Continuous columnNorth :=
      Continuous.subtype_mk ((Continuous.subtype_mk contDiff_columnMatrix₀.continuous _).prodMk
        (continuous_projectiveSouth.comp (continuous_apply 0))) _
    exact Continuous.subtype_mk (incidenceCarrierEquiv.continuous.comp
      (hN.comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous fun p : columnNorthOpen => southChart p.val.val.2 := by
      refine continuousOn_southChart.comp_continuous
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p => ?_
      exact (mem_range_projectiveSouth _).2 p.property
    refine continuous_pi fun m => ?_
    fin_cases m
    · exact hs
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem 0 0
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem 0 1

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section ChartTransfer

attribute [local instance] matSelfCharted

theorem holOn_comp_chart (H : Mat × Line → ℂ) (W : Set (Mat × Line)) (hW : IsOpen W)
    (hH : HolOn ambientIncidenceAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) H W)
    (Φ : (Fin 3 → ℂ) → Mat × Line)
    (hΦ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1 Φ) :
    IsOpen (Φ ⁻¹' W) ∧ ContDiffOn ℂ 1 (H ∘ Φ) (Φ ⁻¹' W) := by
  refine ⟨hW.preimage hΦ.continuous, ?_⟩
  have h1 := ((holOn_ambient_iff H W).1 hH).comp hΦ.contMDiffOn (fun _ h => h)
  exact contMDiffOn_iff_contDiffOn.1 h1

theorem holOn_of_chart (c : OpenPartialHomeomorph Line ℂ) (hc : c ∈ atlas ℂ Line) (i : Fin 2)
    (T : (Fin 3 → ℂ) → ℂ) (W₀ : Set (Fin 3 → ℂ)) (hW₀ : IsOpen W₀) (hT : ContDiffOn ℂ 1 T W₀) :
    let Ψ := fun p : Mat × Line => ![c p.2, p.1 i 0, p.1 i 1]
    IsOpen (Prod.snd ⁻¹' c.source ∩ Ψ ⁻¹' W₀) ∧
      HolOn ambientIncidenceAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) (T ∘ Ψ)
        (Prod.snd ⁻¹' c.source ∩ Ψ ⁻¹' W₀) := by
  intro Ψ
  have hΨ := contMDiffOn_chartCoords c hc i
  refine ⟨hΨ.continuousOn.isOpen_inter_preimage (c.open_source.preimage continuous_snd) hW₀, ?_⟩
  refine (holOn_ambient_iff _ _).2 ?_
  exact (hT.contMDiffOn).comp (hΨ.mono inter_subset_left) (fun _ h => h.2)

theorem contMDiff_columnChart₀ :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1
      (fun x => (columnMatrix₀ x, projectiveSouth (x 0))) :=
  contMDiff_pair contDiff_columnMatrix₀ contMDiff_projectiveSouth_coord

end ChartTransfer

/-- The inverse of the first chart: coordinates `(z, a, b)` of a point with matrix
`[[a, b], [z a, z b]]` and line `[1 : z]`. -/
def columnNorthIso :
    {e : ReducedAnalytic.EvaluatedIso
      (ReducedAnalytic.evaluatedSubset (Set.univ : Set (Fin 3 → ℂ)))
      (ambientIncidenceEvaluated.restrict columnNorthOpen) //
        (∀ x, (e.iso.hom.base ⟨x,Set.mem_univ _⟩).val = incidenceCarrierEquiv (columnNorth x)) ∧
        ∀ p, (e.iso.inv.base p).val =
          ![p.val.val.2.rep 1 / p.val.val.2.rep 0,p.val.val.1 0 0,p.val.val.1 0 1]} := by
  classical
  let Inc : Set (Mat × Line) := {p | LinearMap.range (Matrix.toLin' p.1) ≤ p.2.submodule}
  let mA := subsetModel (Set.univ : Set (Fin 3 → ℂ))
  let mB := restrictModel (manifoldSubsetModel ambientIncidenceAtlas Inc :
    FunctionModel ambientIncidenceEvaluated) columnNorthOpen
  have hS : southChart ∈ atlas ℂ Line := Or.inr rfl
  refine ⟨EvaluatedIso.ofModels mA mB columnNorthHomeo ?_ ?_, fun x => rfl, fun p => ?_⟩
  · -- sections of the incidence variety pull back to holomorphic functions
    intro V s
    refine ⟨⟨fun y => mB.val V s ⟨columnNorthHomeo y.val, y.property⟩, fun y => ?_⟩, rfl⟩
    let q := columnNorthHomeo y.val
    obtain ⟨W, hW, hqW, H, hH, he⟩ := s.property ⟨q.val, ⟨q, y.property, rfl⟩⟩
    obtain ⟨hO, hC⟩ := holOn_comp_chart H W hW hH _ contMDiff_columnChart₀
    exact ⟨_, hO, hqW, H ∘ fun x => (columnMatrix₀ x, projectiveSouth (x 0)), hC,
      fun y' hy' => he ⟨(columnNorthHomeo y'.val).val, ⟨_, y'.property, rfl⟩⟩ hy'⟩
  · -- holomorphic functions extend to the ambient space through the chart inverse
    intro V t
    let FV : Opens ambientIncidenceEvaluated.Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (columnNorthOpen.isOpen.isOpenEmbedding_subtypeVal
          (X := ambientIncidenceEvaluated.Space)).isOpenMap).obj V
    have hq : ∀ z : FV,
        z.val ∈ columnNorthOpen := fun z => by
      obtain ⟨a, _, ha⟩ := z.property; rw [← ha]; exact a.property
    have hqV : ∀ z : FV,
        (⟨z.val, hq z⟩ : columnNorthOpen) ∈ V := fun z => by
      obtain ⟨a, haV, ha⟩ := z.property
      have : a = ⟨z.val, hq z⟩ := Subtype.ext ha
      exact this ▸ haV
    have hmem : ∀ q : columnNorthOpen, q ∈ V →
        columnNorthHomeo.symm q ∈ (Opens.map (TopCat.isoOfHomeo
          (X := (evaluatedSubset (Set.univ : Set (Fin 3 → ℂ))).Space)
          (Y := (ambientIncidenceEvaluated.restrict columnNorthOpen).Space)
          columnNorthHomeo).hom).obj V :=
      fun q hq' => by
        show columnNorthHomeo (columnNorthHomeo.symm q) ∈ V
        rw [Homeomorph.apply_symm_apply]; exact hq'
    let sf := fun z : FV =>
      t.val ⟨columnNorthHomeo.symm ⟨z.val, hq z⟩, hmem _ (hqV z)⟩
    have hsf : sf ∈ manifoldSectionRing ambientIncidenceAtlas Inc FV := fun z => by
      obtain ⟨W₀, hW₀, hzW₀, T, hT, he⟩ := t.property ⟨columnNorthHomeo.symm ⟨z.val, hq z⟩,
        hmem _ (hqV z)⟩
      obtain ⟨hO, hH⟩ := holOn_of_chart southChart hS 0 T W₀ hW₀ hT
      refine ⟨_, hO, ⟨?_, hzW₀⟩, _, hH, fun z' hz' => ?_⟩
      · show z.val.val.2 ∈ southChart.source
        rw [southChart_source]; exact (mem_range_projectiveSouth _).2 (hq z)
      · exact he ⟨columnNorthHomeo.symm ⟨z'.val, hq z'⟩, hmem _ (hqV z')⟩ hz'.2
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show t.val y = t.val ⟨columnNorthHomeo.symm ⟨(columnNorthHomeo y.val).val, _⟩, _⟩
    refine congrArg t.val (Subtype.ext ?_)
    exact (columnNorthHomeo.symm_apply_apply y.val).symm
  · show (columnNorthHomeo.symm p).val = _
    funext m
    fin_cases m
    · exact southChart_eq_div p.property
    · rfl
    · rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The matrix of the second chart. -/
def columnMatrix₁ (x : Fin 3 → ℂ) : Mat := !![x 0*x 1,x 0*x 2;x 1,x 2]

theorem columnMatrix₁_det (x : Fin 3 → ℂ) : (columnMatrix₁ x).det = 0 := by
  rw [Matrix.det_fin_two]; simp [columnMatrix₁]; ring

theorem columnMatrix₁_range (x : Fin 3 → ℂ) :
    LinearMap.range (Matrix.toLin' (columnMatrix₁ x)) ≤ (projectiveNorth (x 0)).submodule := by
  refine (range_toLin'_le_iff _ _).2 fun j => (mem_north_submodule_iff _ _).2 ?_
  fin_cases j <;> simp [columnMatrix₁, Matrix.col]

theorem contDiff_columnMatrix₁ : ContDiff ℂ ⊤ columnMatrix₁ :=
  contDiff_mat_of fun i j => by
    fin_cases i <;> fin_cases j <;> simp [columnMatrix₁] <;> fun_prop

/-- The second chart of the column incidence variety. -/
def columnSouth (x : Fin 3 → ℂ) : ColumnIncidence :=
  ⟨(⟨columnMatrix₁ x,columnMatrix₁_det x⟩,Geometry.Toric.A2.projectiveNorth (x 0)),columnMatrix₁_range x⟩

/-- The open set of the column incidence variety where the line is not horizontal. -/
def columnSouthOpen : TopologicalSpace.Opens AmbientColumnIncidence :=
  ⟨{p | p.val.2.rep 1 ≠ 0}, by
    have : {p : AmbientColumnIncidence | p.val.2.rep 1 ≠ 0} =
        (fun p : AmbientColumnIncidence => p.val.2) ⁻¹' range projectiveNorth := by
      ext p; simp only [mem_setOf_eq, mem_preimage, mem_range_projectiveNorth]
    rw [this]
    exact isOpen_range_projectiveNorth.preimage (continuous_snd.comp continuous_subtype_val)⟩


theorem columnMatrix₁_eq_of_mem {A : Mat} {l : Line}
    (h : LinearMap.range (Matrix.toLin' A) ≤ l.submodule) (hl : l.rep 1 ≠ 0) :
    columnMatrix₁ ![northChart l, A 1 0, A 1 1] = A ∧
      projectiveNorth (northChart l) = l := by
  have hS : l ∈ range projectiveNorth := (mem_range_projectiveNorth l).2 hl
  have hl' := northChart_north_of_mem hS
  have hc := (range_toLin'_le_iff A l).1 h
  rw [← hl'] at hc
  have h0 := (mem_north_submodule_iff _ _).1 (hc 0)
  have h1 := (mem_north_submodule_iff _ _).1 (hc 1)
  refine ⟨?_, hl'⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [columnMatrix₁, Matrix.col]

/-- The second chart as a homeomorphism onto its open image. -/
def columnSouthHomeo : (Set.univ : Set (Fin 3 → ℂ)) ≃ₜ columnSouthOpen where
  toFun x := ⟨incidenceCarrierEquiv (columnSouth x.val), rep_projectiveNorth_one (x.val 0)⟩
  invFun p := ⟨![northChart p.val.val.2, p.val.val.1 1 0, p.val.val.1 1 1], mem_univ _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [columnSouth, incidenceCarrierEquiv, columnMatrix₁,
      northChart_projectiveNorth]
  right_inv p := by
    have h := columnMatrix₁_eq_of_mem p.val.property p.property
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext h.1 h.2
  continuous_toFun := by
    have hN : Continuous columnSouth :=
      Continuous.subtype_mk ((Continuous.subtype_mk contDiff_columnMatrix₁.continuous _).prodMk
        (continuous_projectiveNorth.comp (continuous_apply 0))) _
    exact Continuous.subtype_mk (incidenceCarrierEquiv.continuous.comp
      (hN.comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous fun p : columnSouthOpen => northChart p.val.val.2 := by
      refine continuousOn_northChart.comp_continuous
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p => ?_
      exact (mem_range_projectiveNorth _).2 p.property
    refine continuous_pi fun m => ?_
    fin_cases m
    · exact hs
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem 1 0
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem 1 1

section ChartTransferSouth

attribute [local instance] matSelfCharted

theorem contMDiff_columnChart₁ :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1
      (fun x => (columnMatrix₁ x, projectiveNorth (x 0))) :=
  contMDiff_pair contDiff_columnMatrix₁ contMDiff_projectiveNorth_coord

end ChartTransferSouth

/-- The second chart and its inverse: coordinates `(w, a, b)` of a point with matrix
`[[w a, w b], [a, b]]` and line `[w : 1]`. -/
def columnSouthIso :
    {e : ReducedAnalytic.EvaluatedIso
      (ReducedAnalytic.evaluatedSubset (Set.univ : Set (Fin 3 → ℂ)))
      (ambientIncidenceEvaluated.restrict columnSouthOpen) //
        (∀ x, (e.iso.hom.base ⟨x,Set.mem_univ _⟩).val = incidenceCarrierEquiv (columnSouth x)) ∧
        ∀ p, (e.iso.inv.base p).val =
          ![p.val.val.2.rep 0 / p.val.val.2.rep 1,p.val.val.1 1 0,p.val.val.1 1 1]} := by
  classical
  let Inc : Set (Mat × Line) := {p | LinearMap.range (Matrix.toLin' p.1) ≤ p.2.submodule}
  let mA := subsetModel (Set.univ : Set (Fin 3 → ℂ))
  let mB := restrictModel (manifoldSubsetModel ambientIncidenceAtlas Inc :
    FunctionModel ambientIncidenceEvaluated) columnSouthOpen
  have hS : northChart ∈ atlas ℂ Line := Or.inl rfl
  refine ⟨EvaluatedIso.ofModels mA mB columnSouthHomeo ?_ ?_, fun x => rfl, fun p => ?_⟩
  · -- sections of the incidence variety pull back to holomorphic functions
    intro V s
    refine ⟨⟨fun y => mB.val V s ⟨columnSouthHomeo y.val, y.property⟩, fun y => ?_⟩, rfl⟩
    let q := columnSouthHomeo y.val
    obtain ⟨W, hW, hqW, H, hH, he⟩ := s.property ⟨q.val, ⟨q, y.property, rfl⟩⟩
    obtain ⟨hO, hC⟩ := holOn_comp_chart H W hW hH _ contMDiff_columnChart₁
    exact ⟨_, hO, hqW, H ∘ fun x => (columnMatrix₁ x, projectiveNorth (x 0)), hC,
      fun y' hy' => he ⟨(columnSouthHomeo y'.val).val, ⟨_, y'.property, rfl⟩⟩ hy'⟩
  · -- holomorphic functions extend to the ambient space through the chart inverse
    intro V t
    let FV : Opens ambientIncidenceEvaluated.Space :=
      (IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (columnSouthOpen.isOpen.isOpenEmbedding_subtypeVal
          (X := ambientIncidenceEvaluated.Space)).isOpenMap).obj V
    have hq : ∀ z : FV,
        z.val ∈ columnSouthOpen := fun z => by
      obtain ⟨a, _, ha⟩ := z.property; rw [← ha]; exact a.property
    have hqV : ∀ z : FV,
        (⟨z.val, hq z⟩ : columnSouthOpen) ∈ V := fun z => by
      obtain ⟨a, haV, ha⟩ := z.property
      have : a = ⟨z.val, hq z⟩ := Subtype.ext ha
      exact this ▸ haV
    have hmem : ∀ q : columnSouthOpen, q ∈ V →
        columnSouthHomeo.symm q ∈ (Opens.map (TopCat.isoOfHomeo
          (X := (evaluatedSubset (Set.univ : Set (Fin 3 → ℂ))).Space)
          (Y := (ambientIncidenceEvaluated.restrict columnSouthOpen).Space)
          columnSouthHomeo).hom).obj V :=
      fun q hq' => by
        show columnSouthHomeo (columnSouthHomeo.symm q) ∈ V
        rw [Homeomorph.apply_symm_apply]; exact hq'
    let sf := fun z : FV =>
      t.val ⟨columnSouthHomeo.symm ⟨z.val, hq z⟩, hmem _ (hqV z)⟩
    have hsf : sf ∈ manifoldSectionRing ambientIncidenceAtlas Inc FV := fun z => by
      obtain ⟨W₀, hW₀, hzW₀, T, hT, he⟩ := t.property ⟨columnSouthHomeo.symm ⟨z.val, hq z⟩,
        hmem _ (hqV z)⟩
      obtain ⟨hO, hH⟩ := holOn_of_chart northChart hS 1 T W₀ hW₀ hT
      refine ⟨_, hO, ⟨?_, hzW₀⟩, _, hH, fun z' hz' => ?_⟩
      · show z.val.val.2 ∈ northChart.source
        rw [northChart_source]; exact (mem_range_projectiveNorth _).2 (hq z)
      · exact he ⟨columnSouthHomeo.symm ⟨z'.val, hq z'⟩, hmem _ (hqV z')⟩ hz'.2
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show t.val y = t.val ⟨columnSouthHomeo.symm ⟨(columnSouthHomeo y.val).val, _⟩, _⟩
    refine congrArg t.val (Subtype.ext ?_)
    exact (columnSouthHomeo.symm_apply_apply y.val).symm
  · show (columnSouthHomeo.symm p).val = _
    funext m
    fin_cases m
    · exact northChart_eq_div p.property
    · rfl
    · rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section IncidenceHomeo

theorem columnNorth_transition (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) :
    columnNorth x = columnSouth (transition x) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [columnNorth, columnSouth, columnMatrix₀, columnMatrix₁,
      transition] <;> field_simp
  · show projectiveSouth (x 0) = projectiveNorth (transition x 0)
    rw [projectiveNorthSouth _ (by simp [transition, hx])]
    simp [transition]

theorem columnNorth_inv (q : ColumnIncidence) (h : q.val.2.rep 0 ≠ 0) :
    columnNorth ![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1] = q := by
  have h' := columnMatrix₀_eq_of_mem q.property h
  exact Subtype.ext (Prod.ext (Subtype.ext h'.1) h'.2)

theorem columnSouth_inv (q : ColumnIncidence) (h : q.val.2.rep 1 ≠ 0) :
    columnSouth ![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1] = q := by
  have h' := columnMatrix₁_eq_of_mem q.property h
  exact Subtype.ext (Prod.ext (Subtype.ext h'.1) h'.2)

theorem columnNorth_injective : Injective columnNorth := by
  intro x y h
  have := congrArg (fun q : ColumnIncidence =>
    (![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1] : Fin 3 → ℂ)) h
  have hx := congrArg Subtype.val (columnNorthHomeo.symm_apply_apply ⟨x, mem_univ _⟩)
  have hy := congrArg Subtype.val (columnNorthHomeo.symm_apply_apply ⟨y, mem_univ _⟩)
  exact hx.symm.trans (this.trans hy)

theorem columnSouth_injective : Injective columnSouth := by
  intro x y h
  have := congrArg (fun q : ColumnIncidence =>
    (![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1] : Fin 3 → ℂ)) h
  have hx := congrArg Subtype.val (columnSouthHomeo.symm_apply_apply ⟨x, mem_univ _⟩)
  have hy := congrArg Subtype.val (columnSouthHomeo.symm_apply_apply ⟨y, mem_univ _⟩)
  exact hx.symm.trans (this.trans hy)

theorem columnNorth_eq_columnSouth (x y : Fin 3 → ℂ) (h : columnNorth x = columnSouth y) :
    x 0 ≠ 0 ∧ y = transition x := by
  have hl : projectiveSouth (x 0) = projectiveNorth (y 0) := congrArg (fun q => q.val.2) h
  have hA : columnMatrix₀ x = columnMatrix₁ y := congrArg (fun q => q.val.1.val) h
  have hsrc : projectiveSouth (x 0) ∈ northChart.source := by
    rw [hl, northChart_source]; exact ⟨_, rfl⟩
  obtain ⟨hx0, hxy⟩ := northChart_projectiveSouth hsrc
  rw [hl, northChart_projectiveNorth] at hxy
  refine ⟨hx0, ?_⟩
  have h01 := congrFun (congrFun hA 0) 0
  have h02 := congrFun (congrFun hA 0) 1
  simp [columnMatrix₀, columnMatrix₁] at h01 h02
  funext i
  fin_cases i
  · simp [transition, hxy]
  · show y 1 = transition x 1
    simp only [transition]
    simp [h01, hxy, hx0]
  · show y 2 = transition x 2
    simp only [transition]
    simp [h02, hxy, hx0]

theorem continuous_columnNorth : Continuous columnNorth :=
  Continuous.subtype_mk ((Continuous.subtype_mk contDiff_columnMatrix₀.continuous _).prodMk
    (continuous_projectiveSouth.comp (continuous_apply 0))) _

theorem continuous_columnSouth : Continuous columnSouth :=
  Continuous.subtype_mk ((Continuous.subtype_mk contDiff_columnMatrix₁.continuous _).prodMk
    (continuous_projectiveNorth.comp (continuous_apply 0))) _

/-- The map from the two-chart carrier to the incidence variety. -/
def columnLift : TwoChartSpace → ColumnIncidence :=
  Glue.lift columnNorth columnSouth (fun q => columnNorth_transition q.val q.property)

theorem columnLift_injective : Injective columnLift :=
  Glue.lift_injective _ _ _ columnNorth_injective columnSouth_injective fun x y h => by
    obtain ⟨hx, rfl⟩ := columnNorth_eq_columnSouth x y h
    exact ⟨⟨x, hx⟩, rfl, rfl⟩

open Classical in
/-- The inverse of `columnLift`, chart by chart. -/
def columnInv (q : ColumnIncidence) : TwoChartSpace :=
  if q.val.2.rep 0 ≠ 0 then chart₀ ![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1]
  else chart₁ ![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1]

theorem columnLift_columnInv (q : ColumnIncidence) : columnLift (columnInv q) = q := by
  unfold columnInv
  split_ifs with h
  · exact columnNorth_inv q h
  · have h1 : q.val.2.rep 1 ≠ 0 := by
      have := q.val.2.rep_nonzero
      intro h1; apply this; funext i; fin_cases i
      · simpa using h
      · exact h1
    exact columnSouth_inv q h1

theorem columnInv_eq₀ (q : ColumnIncidence) (h : q.val.2.rep 0 ≠ 0) :
    columnInv q = chart₀ ![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1] :=
  columnLift_injective ((columnLift_columnInv q).trans (columnNorth_inv q h).symm)

theorem columnInv_eq₁ (q : ColumnIncidence) (h : q.val.2.rep 1 ≠ 0) :
    columnInv q = chart₁ ![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1] :=
  columnLift_injective ((columnLift_columnInv q).trans (columnSouth_inv q h).symm)

theorem continuous_columnInv : Continuous columnInv := by
  rw [continuous_iff_continuousAt]
  intro q
  have hq : q.val.2.rep 0 ≠ 0 ∨ q.val.2.rep 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply q.val.2.rep_nonzero
    funext i; fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  have hcoords : ∀ (c : OpenPartialHomeomorph Line ℂ) (i : Fin 2),
      ContinuousOn (fun q : ColumnIncidence => (![c q.val.2, q.val.1.val i 0, q.val.1.val i 1] :
        Fin 3 → ℂ)) {q | q.val.2 ∈ c.source} := fun c i => by
    refine continuousOn_pi.2 fun m => ?_
    fin_cases m
    · exact c.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun _ h => h)
    · exact ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).matrix_elem i 0).continuousOn
    · exact ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).matrix_elem i 1).continuousOn
  rcases hq with h | h
  · have hO : IsOpen {q : ColumnIncidence | q.val.2 ∈ southChart.source} :=
      southChart.open_source.preimage (continuous_snd.comp continuous_subtype_val)
    have hm : q ∈ {q : ColumnIncidence | q.val.2 ∈ southChart.source} := by
      show q.val.2 ∈ southChart.source
      rw [southChart_source]; exact (mem_range_projectiveSouth _).2 h
    have hev : columnInv =ᶠ[𝓝 q] fun q =>
        chart₀ ![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1] := by
      filter_upwards [hO.mem_nhds hm] with q' hq'
      have : q'.val.2.rep 0 ≠ 0 := by
        have : q'.val.2 ∈ range projectiveSouth := by rw [← southChart_source]; exact hq'
        exact (mem_range_projectiveSouth _).1 this
      exact columnInv_eq₀ q' this
    refine ContinuousAt.congr ?_ hev.symm
    exact (twoChartManifold.2.2.1.continuous.continuousAt).comp
      ((hcoords southChart 0).continuousAt (hO.mem_nhds hm))
  · have hO : IsOpen {q : ColumnIncidence | q.val.2 ∈ northChart.source} :=
      northChart.open_source.preimage (continuous_snd.comp continuous_subtype_val)
    have hm : q ∈ {q : ColumnIncidence | q.val.2 ∈ northChart.source} := by
      show q.val.2 ∈ northChart.source
      rw [northChart_source]; exact (mem_range_projectiveNorth _).2 h
    have hev : columnInv =ᶠ[𝓝 q] fun q =>
        chart₁ ![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1] := by
      filter_upwards [hO.mem_nhds hm] with q' hq'
      have : q'.val.2.rep 1 ≠ 0 := by
        have : q'.val.2 ∈ range projectiveNorth := by rw [← northChart_source]; exact hq'
        exact (mem_range_projectiveNorth _).1 this
      exact columnInv_eq₁ q' this
    refine ContinuousAt.congr ?_ hev.symm
    exact (twoChartManifold.2.2.2.1.continuous.continuousAt).comp
      ((hcoords northChart 1).continuousAt (hO.mem_nhds hm))

/-- The two-chart carrier is homeomorphic to the column incidence variety. -/
def columnHomeo : TwoChartSpace ≃ₜ ColumnIncidence where
  toFun := columnLift
  invFun := columnInv
  left_inv z := columnLift_injective (columnLift_columnInv (columnLift z))
  right_inv := columnLift_columnInv
  continuous_toFun := Glue.continuous_lift _ _ _ continuous_columnNorth continuous_columnSouth
  continuous_invFun := continuous_columnInv

end IncidenceHomeo

/-- The complex structure of the column incidence variety, from the two charts. -/
def columnAtlas : Atlas (Fin 3 → ℂ) ColumnIncidence :=
  ⟨by letI := twoChartAtlas.charts; exact ManifoldAtlasTransport.chartedSpace columnHomeo, by
    let _ := twoChartAtlas.charts
    have := twoChartAtlas.manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, Fin 3 → ℂ) 1 columnHomeo⟩

theorem columnHomeo_bihol : Bihol twoChartAtlas.charts columnAtlas.charts columnHomeo := by
  let _ := twoChartAtlas.charts
  have := twoChartAtlas.manifold
  let _ : ChartedSpace (Fin 3 → ℂ) ColumnIncidence := columnAtlas.charts
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := Fin 3 → ℂ) columnHomeo
  refine ⟨?_, ?_⟩
  · have h := D.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, hD] at h
    exact h
  · have h := D.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, hD] at h
    exact h

/-- **The column incidence variety is the two-chart threefold.** -/
def incidenceComparison : {e : TwoChartSpace ≃ₜ ColumnIncidence //
    Bihol twoChartAtlas.charts columnAtlas.charts e ∧
    e ∘ chart₀ = columnNorth ∧ e ∘ chart₁ = columnSouth} :=
  ⟨columnHomeo, columnHomeo_bihol, rfl, rfl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section IncidenceHolomorphy

attribute [local instance] matSelfCharted

/-- A map out of the two-chart carrier is holomorphic when it is holomorphic in both charts. -/
theorem twoChart_holomorphic_of_charts {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace H] (I : ModelWithCorners ℂ F H) [TopologicalSpace N] [ChartedSpace H N]
    (G : TwoChartSpace → N)
    (h0 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) I 1 (G ∘ chart₀))
    (h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) I 1 (G ∘ chart₁)) :
    letI := twoChartAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) I 1 G := by
  letI := twoChartAtlas.charts
  intro z
  have hz : z ∈ range chart₀ ∪ range chart₁ := twoChartManifold.2.2.2.2.2.2.1 ▸ mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hx := chart₀_localDiffeomorph x
    have hev : G =ᶠ[𝓝 (chart₀ x)] (G ∘ chart₀) ∘ hx.localInverse := by
      filter_upwards [hx.localInverse_eventuallyEq_right] with w hw
      simp only [comp_apply] at hw ⊢
      rw [hw]; rfl
    exact ((h0 _).comp _ hx.localInverse_contMDiffAt).congr_of_eventuallyEq hev
  · have hy := chart₁_localDiffeomorph y
    have hev : G =ᶠ[𝓝 (chart₁ y)] (G ∘ chart₁) ∘ hy.localInverse := by
      filter_upwards [hy.localInverse_eventuallyEq_right] with w hw
      simp only [comp_apply] at hw ⊢
      rw [hw]; rfl
    exact ((h1 _).comp _ hy.localInverse_contMDiffAt).congr_of_eventuallyEq hev

theorem contMDiff_columnChart₁' :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1
      (fun x => (columnMatrix₁ x, projectiveNorth (x 0))) :=
  contMDiff_pair contDiff_columnMatrix₁ contMDiff_projectiveNorth_coord

/-- The inclusion of the column incidence variety into `Mat × ℙ¹`. -/
def columnInclusion (q : ColumnIncidence) : Mat × Line := (q.val.1.val, q.val.2)

theorem columnInclusion_holomorphic :
    letI := columnAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1 columnInclusion := by
  let _ := columnAtlas.charts
  let _ := twoChartAtlas.charts
  have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)) 1
      (columnInclusion ∘ columnHomeo) :=
    twoChart_holomorphic_of_charts _ _ contMDiff_columnChart₀ contMDiff_columnChart₁'
  have h2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 columnHomeo.symm := columnHomeo_bihol.2
  have := h1.comp h2
  convert this using 1
  funext q
  simp

theorem columnNorth_holomorphic :
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts columnNorth :=
  hol_comp _ _ _ twoChartManifold.2.2.2.2.1 columnHomeo_bihol.1

theorem columnSouth_holomorphic :
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts columnSouth :=
  hol_comp _ _ _ twoChartManifold.2.2.2.2.2.1 columnHomeo_bihol.1

/-- A holomorphic function on an open subset of the incidence variety extends holomorphically to
a neighbourhood in `Mat × ℙ¹` of each point of a chart domain. -/
theorem columnIncidence_localExtension (c : OpenPartialHomeomorph Line ℂ) (hc : c ∈ atlas ℂ Line)
    (i : Fin 2) (φ : (Fin 3 → ℂ) → ColumnIncidence)
    (hφ : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts φ)
    (hinv : ∀ q : ColumnIncidence, q.val.2 ∈ c.source →
      φ ![c q.val.2, q.val.1.val i 0, q.val.1.val i 1] = q)
    (U : Opens ColumnIncidence) (t : U → ℂ)
    (ht : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 t)
    (q : U) (hq : q.val.val.2 ∈ c.source) :
    ∃ W : Set (Mat × Line), IsOpen W ∧ columnInclusion q.val ∈ W ∧ ∃ H : Mat × Line → ℂ,
      HolOn ambientIncidenceAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) H W ∧
      ∀ q' : U, columnInclusion q'.val ∈ W → H (columnInclusion q'.val) = t q' := by
  classical
  letI := columnAtlas.charts
  haveI := columnAtlas.manifold
  have hφc : Continuous φ := hφ.continuous
  let O : Opens (Fin 3 → ℂ) := ⟨φ ⁻¹' U, U.isOpen.preimage hφc⟩
  let T : (Fin 3 → ℂ) → ℂ := fun x => if hx : φ x ∈ U then t ⟨φ x, hx⟩ else 0
  have hT : ContDiffOn ℂ 1 T O := by
    have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun w : O => (⟨φ w.val, w.property⟩ : U)) :=
      (ComplexManifold.holomorphic_into_open_iff U _).2 (hφ.comp contMDiff_subtype_val)
    have hres : (fun w : O => T w.val) = t ∘ fun w : O => (⟨φ w.val, w.property⟩ : U) :=
      funext fun w => dif_pos w.property
    have hc' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun w : O => T w.val) := by
      rw [hres]; exact ht.comp hρ
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun w : O => T w.val) ⟨w, hw⟩ := hc' _
    rw [contMDiffAt_subtype_iff] at h1
    exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
  obtain ⟨hO, hH⟩ := holOn_of_chart c hc i T O O.isOpen hT
  refine ⟨_, hO, ⟨hq, ?_⟩, _, hH, fun q' hq' => ?_⟩
  · show φ ![c q.val.val.2, q.val.val.1.val i 0, q.val.val.1.val i 1] ∈ U
    rw [hinv q.val hq]; exact q.property
  · have hq'' := hinv q'.val hq'.1
    show T ![c q'.val.val.2, q'.val.val.1.val i 0, q'.val.val.1.val i 1] = t q'
    have hm : φ ![c q'.val.val.2, q'.val.val.1.val i 0, q'.val.val.1.val i 1] ∈ U := by
      rw [hq'']; exact q'.property
    simp only [T, dif_pos hm]
    congr 1
    exact Subtype.ext hq''

end IncidenceHolomorphy

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section SheafComparison

attribute [local instance] matSelfCharted

theorem rep_ne_zero_of_mem_southChart {l : Line} (h : l ∈ southChart.source) : l.rep 0 ≠ 0 := by
  rw [southChart_source] at h; exact (mem_range_projectiveSouth _).1 h

theorem rep_ne_zero_of_mem_northChart {l : Line} (h : l ∈ northChart.source) : l.rep 1 ≠ 0 := by
  rw [northChart_source] at h; exact (mem_range_projectiveNorth _).1 h

theorem mem_southChart_or_northChart (l : Line) : l ∈ southChart.source ∨ l ∈ northChart.source := by
  rw [southChart_source, northChart_source]
  rcases mem_range_projectiveNorth_or_south l with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- **The sheaf of the incidence manifold is the reduced sheaf of the incidence variety.** -/
def columnSheafComparison :
    {e : ReducedAnalytic.EvaluatedIso (ReducedAnalytic.manifoldEvaluated columnAtlas)
      ambientIncidenceEvaluated // ∀ x, e.iso.hom.base x = incidenceCarrierEquiv x} := by
  classical
  let Inc : Set (Mat × Line) := {p | LinearMap.range (Matrix.toLin' p.1) ≤ p.2.submodule}
  let mA := manifoldModel columnAtlas
  let mB : FunctionModel ambientIncidenceEvaluated := manifoldSubsetModel ambientIncidenceAtlas Inc
  have hS : southChart ∈ atlas ℂ Line := Or.inr rfl
  have hN : northChart ∈ atlas ℂ Line := Or.inl rfl
  refine ⟨EvaluatedIso.ofModels mA mB incidenceCarrierEquiv ?_ ?_, fun x => rfl⟩
  · intro V s
    letI := columnAtlas.charts
    haveI := columnAtlas.manifold
    let U : Opens ColumnIncidence :=
      (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated columnAtlas).Space)
        (Y := ambientIncidenceEvaluated.Space) incidenceCarrierEquiv).hom).obj V
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1
        (fun y : U => s.val ⟨incidenceCarrierEquiv y.val, y.property⟩) := by
      intro y
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨incidenceCarrierEquiv y.val, y.property⟩
      have hH' := (holOn_ambient_iff H W).1 hH
      have hc : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H (columnInclusion y'.val)) y :=
        (hH'.contMDiffAt (hW.mem_nhds hyW)).comp y
          ((columnInclusion_holomorphic y.val).comp y (contMDiff_subtype_val y))
      refine hc.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | columnInclusion y'.val ∈ W} :=
        hW.preimage (columnInclusion_holomorphic.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨incidenceCarrierEquiv y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨incidenceCarrierEquiv y.val, y.property⟩,
      contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro V t
    letI := columnAtlas.charts
    haveI := columnAtlas.manifold
    let U : Opens ColumnIncidence :=
      (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated columnAtlas).Space)
        (Y := ambientIncidenceEvaluated.Space) incidenceCarrierEquiv).hom).obj V
    let tf : U → ℂ := mA.val _ t
    have ht : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ tf := t.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hmem : ∀ z : V, incidenceCarrierEquiv.symm z.val ∈ U := fun z => by
      show incidenceCarrierEquiv (incidenceCarrierEquiv.symm z.val) ∈ V
      have := incidenceCarrierEquiv.apply_symm_apply z.val
      exact this ▸ z.property
    let sf : V → ℂ := fun z => tf ⟨incidenceCarrierEquiv.symm z.val, hmem z⟩
    have hsf : sf ∈ manifoldSectionRing ambientIncidenceAtlas Inc V := fun z => by
      let q : U := ⟨incidenceCarrierEquiv.symm z.val, hmem z⟩
      have key : ∀ (c : OpenPartialHomeomorph Line ℂ) (hc : c ∈ atlas ℂ Line) (i : Fin 2)
          (φ : (Fin 3 → ℂ) → ColumnIncidence)
          (hφ : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts φ)
          (hinv : ∀ q : ColumnIncidence, q.val.2 ∈ c.source →
            φ ![c q.val.2, q.val.1.val i 0, q.val.1.val i 1] = q),
          q.val.val.2 ∈ c.source →
          ∃ W : Set (Mat × Line), IsOpen W ∧ z.val.val ∈ W ∧ ∃ H : Mat × Line → ℂ,
            HolOn ambientIncidenceAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) H W ∧
            ∀ z' : V, z'.val.val ∈ W → H z'.val.val = sf z' := by
        intro c hc i φ hφ hinv hq
        obtain ⟨W, hW, hqW, H, hH, he⟩ :=
          columnIncidence_localExtension c hc i φ hφ hinv U tf ht q hq
        exact ⟨W, hW, hqW, H, hH, fun z' hz' => he ⟨incidenceCarrierEquiv.symm z'.val, hmem z'⟩ hz'⟩
      rcases mem_southChart_or_northChart q.val.val.2 with h | h
      · exact key southChart hS 0 columnNorth columnNorth_holomorphic
          (fun q hq => columnNorth_inv q (rep_ne_zero_of_mem_southChart hq)) h
      · exact key northChart hN 1 columnSouth columnSouth_holomorphic
          (fun q hq => columnSouth_inv q (rep_ne_zero_of_mem_northChart hq)) h
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show tf y = tf ⟨incidenceCarrierEquiv.symm (incidenceCarrierEquiv y.val), _⟩
    exact congrArg tf (Subtype.ext (incidenceCarrierEquiv.symm_apply_apply y.val).symm)

end SheafComparison

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The projection of the incidence variety to the node. -/
def columnProjection (p : ColumnIncidence) : Node := p.val.1

section Projection

attribute [local instance] matSelfCharted

/-- **The resolution map is holomorphic**, as a morphism of evaluated spaces. -/
def columnProjectionHol :
    {f : ReducedAnalytic.EvaluatedMap (ReducedAnalytic.manifoldEvaluated columnAtlas) nodeEvaluated //
      ∀ x, f.map.base x = columnProjection x} := by
  classical
  let mA := manifoldModel columnAtlas
  let mB : FunctionModel nodeEvaluated := subsetModel {A : Mat | A.det = 0}
  have hc : Continuous columnProjection := continuous_fst.comp continuous_subtype_val
  let F : (manifoldEvaluated columnAtlas).Space ⟶ nodeEvaluated.Space :=
    TopCat.ofHom ⟨columnProjection, hc⟩
  refine ⟨EvaluatedMap.ofModels mA mB F ?_ ?_, fun x => rfl⟩
  · intro V s
    letI := columnAtlas.charts
    haveI := columnAtlas.manifold
    let U : Opens ColumnIncidence := (Opens.map F).obj V
    have hmat : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun q : ColumnIncidence => q.val.1.val) :=
      contMDiff_fst.comp columnInclusion_holomorphic
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1
        (fun y : U => s.val ⟨F y.val, y.property⟩) := by
      intro y
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨F y.val, y.property⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H y'.val.val.1.val) y :=
        ((hH.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((hmat y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | y'.val.val.1.val ∈ W} :=
        hW.preimage (hmat.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨F y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨F y.val, y.property⟩, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro y a ha
    exact (evaluateStalk_isUnit_iff {A : Mat | A.det = 0} y a).2 ha

end Projection

theorem columnProjection_charts :
    (∀ x, (columnProjection (columnNorth x)).val = columnMatrix₀ x) ∧
    ∀ x, (columnProjection (columnSouth x)).val = columnMatrix₁ x := by constructor <;> intro x <;> rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section NodeModel

/-- The entries of a `2 × 2` matrix as a vector. -/
def matVec (A : Mat) : Fin 4 → ℂ := ![A 0 0, A 0 1, A 1 0, A 1 1]

/-- The `2 × 2` matrix with given entries. -/
def vecMat (y : Fin 4 → ℂ) : Mat := !![y 0, y 1; y 2, y 3]

theorem vecMat_matVec (A : Mat) : vecMat (matVec A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matVec_vecMat (y : Fin 4 → ℂ) : matVec (vecMat y) = y := by
  funext i; fin_cases i <;> rfl

theorem contDiff_matVec : ContDiff ℂ ⊤ matVec := by
  refine contDiff_pi.2 fun m => ?_
  fin_cases m
  · exact contDiff_entry 0 0
  · exact contDiff_entry 0 1
  · exact contDiff_entry 1 0
  · exact contDiff_entry 1 1

theorem contDiff_vecMat : ContDiff ℂ ⊤ vecMat :=
  contDiff_mat_of fun i j => by
    fin_cases i <;> fin_cases j <;> simp [vecMat] <;> exact contDiff_apply ℂ ℂ _

/-- The node as a zero model in `ℂ⁴`. -/
def nodeZeroModel : ZeroModel where
  dimension := 4
  equations := 1
  domain := ⊤
  defining y := ![y 0 * y 3 - y 1 * y 2]
  holomorphic := by
    refine (contDiff_pi.2 fun m => ?_).contDiffOn
    fin_cases m
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    fun_prop

theorem mem_nodeZeroModel_iff (A : Mat) : matVec A ∈ nodeZeroModel.support ↔ A.det = 0 := by
  show (matVec A ∈ (⊤ : Opens (Fin 4 → ℂ)) ∧
    (![matVec A 0 * matVec A 3 - matVec A 1 * matVec A 2] : Fin 1 → ℂ) = 0) ↔ _
  rw [Matrix.det_fin_two]
  constructor
  · rintro ⟨-, h⟩
    simpa [matVec] using congrFun h 0
  · intro h
    refine ⟨trivial, ?_⟩
    funext m; fin_cases m
    simpa [matVec] using h

theorem det_vecMat_of_mem (y : nodeZeroModel.support) : (vecMat y.val).det = 0 := by
  have hy := y.property
  rw [← matVec_vecMat y.val] at hy
  exact (mem_nodeZeroModel_iff _).1 hy

/-- The node is homeomorphic to its zero model. -/
def nodeHomeo : (nodeEvaluated.restrict ⊤).Space ≃ₜ nodeZeroModel.support where
  toFun p := ⟨matVec p.val.val, (mem_nodeZeroModel_iff _).2 p.val.property⟩
  invFun y := ⟨⟨vecMat y.val, det_vecMat_of_mem y⟩, trivial⟩
  left_inv p := Subtype.ext (Subtype.ext (vecMat_matVec _))
  right_inv y := Subtype.ext (matVec_vecMat _)
  continuous_toFun := Continuous.subtype_mk (contDiff_matVec.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (contDiff_vecMat.continuous.comp continuous_subtype_val) _) _

end NodeModel

theorem node_isReducedAnalytic : ReducedAnalytic.IsReducedAnalytic nodeEvaluated := by
  classical
  refine ⟨inferInstanceAs (T2Space {A : Mat // A.det = 0}),
    @TopologicalSpace.Subtype.secondCountableTopology Mat _ {A : Mat | A.det = 0}
      (inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))), fun x => ?_⟩
  refine ⟨⊤, trivial, nodeZeroModel, ⟨?_⟩⟩
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated) ⊤
  let mB := subsetModel nodeZeroModel.support
  let FU : Opens (nodeEvaluated.restrict ⊤).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((⊤ : Opens nodeEvaluated.Space).isOpen.isOpenEmbedding_subtypeVal
        (X := nodeEvaluated.Space)).isOpenMap
  refine EvaluatedIso.ofModels mA mB nodeHomeo ?_ ?_
  · intro V s
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict ⊤).Space)
      (Y := (evaluatedSubset nodeZeroModel.support).Space) nodeHomeo).hom).obj V
    have hpt : ∀ z : FU.obj P, ∃ a : (nodeEvaluated.restrict ⊤).Space, a ∈ P ∧ a.val = z.val :=
      fun z => z.property
    have hmem : ∀ z : FU.obj P,
        (⟨matVec z.val.val, (mem_nodeZeroModel_iff _).2 z.val.property⟩ : nodeZeroModel.support) ∈ V :=
      fun z => by
        obtain ⟨a, ha, haz⟩ := hpt z
        have : nodeHomeo a = ⟨matVec z.val.val, (mem_nodeZeroModel_iff _).2 z.val.property⟩ :=
          Subtype.ext (congrArg (fun w : nodeEvaluated.Space => matVec w.val) haz)
        exact this ▸ ha
    let tf : FU.obj P → ℂ := fun z =>
      s.val ⟨⟨matVec z.val.val, (mem_nodeZeroModel_iff _).2 z.val.property⟩, hmem z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FU.obj P) := fun z => by
      obtain ⟨W, hW, hzW, h, hh, he⟩ := s.property
        ⟨⟨matVec z.val.val, (mem_nodeZeroModel_iff _).2 z.val.property⟩, hmem z⟩
      exact ⟨matVec ⁻¹' W, hW.preimage contDiff_matVec.continuous, hzW, h ∘ matVec,
        hh.comp (contDiff_matVec.of_le le_top).contDiffOn (fun _ h => h),
        fun z' hz' => he ⟨⟨matVec z'.val.val, (mem_nodeZeroModel_iff _).2 z'.val.property⟩,
          hmem z'⟩ hz'⟩
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict ⊤).Space)
      (Y := (evaluatedSubset nodeZeroModel.support).Space) nodeHomeo).hom).obj V
    have hP : ∀ w : V, nodeHomeo.symm w.val ∈ P := fun w => by
      show nodeHomeo (nodeHomeo.symm w.val) ∈ V
      have := nodeHomeo.apply_symm_apply w.val
      exact this ▸ w.property
    let pt : V → FU.obj P := fun w => ⟨(nodeHomeo.symm w.val).val, ⟨_, hP w, rfl⟩⟩
    let tv : FU.obj P → ℂ := fun z => t.val z
    let sf : V → ℂ := fun w => tv (pt w)
    have hsf : sf ∈ sectionRing (nodeZeroModel.support) V := fun w => by
      obtain ⟨W, hW, hwW, g, hg, he⟩ := t.property (pt w)
      exact ⟨vecMat ⁻¹' W, hW.preimage contDiff_vecMat.continuous, hwW, g ∘ vecMat,
        hg.comp (contDiff_vecMat.of_le le_top).contDiffOn (fun _ h => h),
        fun w' hw' => he (pt w') hw'⟩
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show tv ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ = tv (pt ⟨nodeHomeo y.val, y.property⟩)
    congr 1
    apply Subtype.ext
    show y.val.val = (nodeHomeo.symm (nodeHomeo y.val)).val
    rw [nodeHomeo.symm_apply_apply]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The point of the zero fibre over a line. -/
def columnZero (l : Line) : ColumnIncidence := ⟨(⟨0,by simp⟩,l),by simp⟩

theorem columnProjection_eq_zero_iff (p : ColumnIncidence) :
    columnProjection p = ⟨0,by simp⟩ ↔ p = columnZero p.val.2 := by
  constructor
  · intro h
    exact Subtype.ext (Prod.ext h rfl)
  · intro h
    rw [h]; rfl

/-- The zero fibre of the resolution is the projective line. -/
def zeroFibreHomeomorph : {e : Line ≃ₜ {p : ColumnIncidence // columnProjection p = ⟨0,by simp⟩} //
    (∀ l, (e l).val = columnZero l) ∧ ∀ p, e.symm p = p.val.val.2} :=
  ⟨{ toFun := fun l => ⟨columnZero l, rfl⟩
     invFun := fun p => p.val.val.2
     left_inv := fun _ => rfl
     right_inv := fun p => Subtype.ext ((columnProjection_eq_zero_iff p.val).1 p.property).symm
     continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
       (continuous_const.prodMk continuous_id) _) _
     continuous_invFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) },
   fun _ => rfl, fun _ => rfl⟩

theorem columnHomeo_zeroSection (l : Line) : columnHomeo (zeroSection l) = columnZero l := by
  rcases mem_range_projectiveNorth_or_south l with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · rw [zeroSection_spec.2.2.2]
    show columnSouth ![w,0,0] = _
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [columnSouth, columnMatrix₁, columnZero]
    · rfl
  · rw [zeroSection_spec.2.2.1]
    show columnNorth ![z,0,0] = _
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [columnNorth, columnMatrix₀, columnZero]
    · rfl

theorem columnZero_holomorphic :
    Hol (inferInstance : ChartedSpace ℂ Line) columnAtlas.charts columnZero ∧
    incidenceComparison.val ∘ zeroSection = columnZero := by
  have h : incidenceComparison.val ∘ zeroSection = columnZero := funext columnHomeo_zeroSection
  refine ⟨?_, h⟩
  rw [← h]
  exact hol_comp _ _ _ zeroSection_spec.2.1 columnHomeo_bihol.1

theorem columnProjection_surjective : Surjective columnProjection := by
  intro A
  by_cases h0 : A.val.col 0 = 0
  · by_cases h1 : A.val.col 1 = 0
    · refine ⟨⟨(A, projectiveSouth 0), (range_toLin'_le_iff _ _).2 fun j => ?_⟩, rfl⟩
      fin_cases j
      · simp only [Fin.zero_eta]; rw [h0]; exact Submodule.zero_mem _
      · simp only [Fin.mk_one]; rw [h1]; exact Submodule.zero_mem _
    · refine ⟨⟨(A, Projectivization.mk ℂ (A.val.col 1) h1), (range_toLin'_le_iff _ _).2 fun j => ?_⟩, rfl⟩
      rw [Projectivization.submodule_mk]
      fin_cases j
      · simp only [Fin.zero_eta]; rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.mem_span_singleton_self _
  · refine ⟨⟨(A, Projectivization.mk ℂ (A.val.col 0) h0), (range_toLin'_le_iff _ _).2 fun j => ?_⟩, rfl⟩
    rw [Projectivization.submodule_mk]
    fin_cases j
    · exact Submodule.mem_span_singleton_self _
    · -- the second column is proportional to the first since the determinant vanishes
      have hd := A.property
      rw [Matrix.det_fin_two] at hd
      rw [Submodule.mem_span_singleton]
      have hc0 : A.val 0 0 ≠ 0 ∨ A.val 1 0 ≠ 0 := by
        by_contra hc; push_neg at hc
        apply h0; funext i; fin_cases i
        · exact hc.1
        · exact hc.2
      rcases hc0 with h | h
      · refine ⟨A.val 0 1 / A.val 0 0, ?_⟩
        funext i; fin_cases i
        · simp [Matrix.col]; field_simp
        · simp [Matrix.col]; field_simp; linear_combination -hd
      · refine ⟨A.val 1 1 / A.val 1 0, ?_⟩
        funext i; fin_cases i
        · simp [Matrix.col]; field_simp; linear_combination hd
        · simp [Matrix.col]; field_simp

theorem columnProjection_proper : IsProperMap columnProjection := by
  have h1 : IsProperMap (Subtype.val : ColumnIncidence → Node × Line) :=
    columnIncidence_closed.isProperMap_subtypeVal
  exact isProperMap_fst_of_compactSpace.comp h1

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section ZeroFibre

attribute [local instance] matSelfCharted

theorem columnLine_holomorphic :
    letI := columnAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : ColumnIncidence => q.val.2) := by
  letI := columnAtlas.charts
  show ContMDiff _ _ 1 (Prod.snd ∘ columnInclusion)
  exact contMDiff_snd.comp columnInclusion_holomorphic

/-- The zero fibre with its reduced structure is the projective line. -/
def columnZeroReducedIso : {e : ReducedAnalytic.EvaluatedIso
    (ReducedAnalytic.manifoldEvaluated (⟨inferInstance,lineIsManifoldOne⟩ : Atlas ℂ Line))
    (ReducedAnalytic.manifoldSubset columnAtlas {p | columnProjection p = ⟨0,by simp⟩}) //
      (∀ l, (e.iso.hom.base l).val = columnZero l) ∧ ∀ p, e.iso.inv.base p = p.val.val.2} := by
  classical
  let Z0 : Set ColumnIncidence := {p | columnProjection p = ⟨0,by simp⟩}
  let la : Atlas ℂ Line := ⟨inferInstance,lineIsManifoldOne⟩
  let mA := manifoldModel la
  let mB := manifoldSubsetModel columnAtlas Z0
  let h := zeroFibreHomeomorph.val
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl, fun _ => rfl⟩
  · intro V s
    let U : Opens Line := (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated la).Space)
      (Y := (manifoldSubset columnAtlas Z0).Space) h).hom).obj V
    have hsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun y : U => s.val ⟨h y.val, y.property⟩) := by
      intro y
      letI := columnAtlas.charts
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨h y.val, y.property⟩
      have hH' : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H W := hH
      have hz : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 columnZero := columnZero_holomorphic.1
      have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H (columnZero y'.val)) y :=
        (hH'.contMDiffAt (hW.mem_nhds hyW)).comp y ((hz y.val).comp y (contMDiff_subtype_val y))
      refine hc.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | columnZero y'.val ∈ W} :=
        hW.preimage (hz.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨h y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨h y.val, y.property⟩, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro V t
    letI := columnAtlas.charts
    haveI := columnAtlas.manifold
    let U : Opens Line := (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated la).Space)
      (Y := (manifoldSubset columnAtlas Z0).Space) h).hom).obj V
    let tf : U → ℂ := mA.val _ t
    have ht : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      have h' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ tf := t.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hmem : ∀ z : V, z.val.val.val.2 ∈ U := fun z => by
      show h z.val.val.val.2 ∈ V
      have : h z.val.val.val.2 = z.val := zeroFibreHomeomorph.val.apply_symm_apply z.val
      exact this ▸ z.property
    let sf : V → ℂ := fun z => tf ⟨z.val.val.val.2, hmem z⟩
    let W : Opens ColumnIncidence := ⟨{q | q.val.2 ∈ U},
      U.isOpen.preimage (continuous_snd.comp continuous_subtype_val)⟩
    let H : ColumnIncidence → ℂ := fun q => if hq : q.val.2 ∈ U then tf ⟨q.val.2, hq⟩ else 0
    have hHW : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H W := by
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => (⟨q.val.val.2, q.property⟩ : U)) :=
        (ComplexManifold.holomorphic_into_open_iff U _).2
          (columnLine_holomorphic.comp contMDiff_subtype_val)
      have hres : (fun q : W => H q.val) = tf ∘ fun q : W => (⟨q.val.val.2, q.property⟩ : U) :=
        funext fun q => dif_pos q.property
      have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => H q.val) := by
        rw [hres]; exact ht.comp hρ
      intro q hq
      have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => H q.val) ⟨q, hq⟩ := hc _
      rw [contMDiffAt_subtype_iff] at h1
      exact h1.contMDiffWithinAt
    have hsf : sf ∈ manifoldSectionRing columnAtlas Z0 V := fun z =>
      ⟨W, W.isOpen, hmem z, H, hHW, fun z' hz' => dif_pos hz'⟩
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    rfl

end ZeroFibre

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section PuncturedInverse

theorem line_eq_of_mem {l : Line} {c : Fin 2 → ℂ} (hc : c ≠ 0) (h : c ∈ l.submodule) :
    Projectivization.mk ℂ c hc = l := by
  have hl : l.submodule = Submodule.span ℂ {l.rep} := by
    conv_lhs => rw [← projMk_rep l]
    exact Projectivization.submodule_mk _ _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hl ▸ h)
  conv_rhs => rw [← projMk_rep l]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hc l.rep_nonzero).2 ⟨a, ha⟩

theorem col_mem_of_det {A : Mat} (hA : A.det = 0) (j : Fin 2) (hj : A.col j ≠ 0) (i : Fin 2) :
    A.col i ∈ (Projectivization.mk ℂ (A.col j) hj).submodule := by
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  rw [Matrix.det_fin_two] at hA
  have hj' : A 0 j ≠ 0 ∨ A 1 j ≠ 0 := by
    by_contra hc; push_neg at hc
    apply hj; funext k; fin_cases k
    · exact hc.1
    · exact hc.2
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  all_goals obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact ⟨1, by simp⟩
  · rcases hj' with h | h
    · refine ⟨A 0 1 / A 0 0, ?_⟩
      funext k; fin_cases k
      · simp [Matrix.col]; field_simp
      · simp [Matrix.col]; field_simp; linear_combination -hA
    · refine ⟨A 1 1 / A 1 0, ?_⟩
      funext k; fin_cases k
      · simp [Matrix.col]; field_simp; linear_combination hA
      · simp [Matrix.col]; field_simp
  · rcases hj' with h | h
    · refine ⟨A 0 0 / A 0 1, ?_⟩
      funext k; fin_cases k
      · simp [Matrix.col]; field_simp
      · simp [Matrix.col]; field_simp; linear_combination hA
    · refine ⟨A 1 0 / A 1 1, ?_⟩
      funext k; fin_cases k
      · simp [Matrix.col]; field_simp; linear_combination -hA
      · simp [Matrix.col]; field_simp
  · exact ⟨1, by simp⟩

theorem range_le_of_col {A : Mat} (hA : A.det = 0) (j : Fin 2) (hj : A.col j ≠ 0) :
    LinearMap.range (Matrix.toLin' A) ≤ (Projectivization.mk ℂ (A.col j) hj).submodule :=
  (range_toLin'_le_iff _ _).2 (col_mem_of_det hA j hj)

open Classical in
/-- The line spanned by the image of a nonzero rank-one matrix. -/
def lineOfMat (A : Mat) : Line :=
  if h : A.col 0 ≠ 0 then Projectivization.mk ℂ (A.col 0) h
  else if h' : A.col 1 ≠ 0 then Projectivization.mk ℂ (A.col 1) h' else projectiveSouth 0

theorem exists_col_ne_zero {A : Mat} (hA : A ≠ 0) : ∃ j, A.col j ≠ 0 := by
  by_contra h; push_neg at h
  apply hA; ext i k
  exact congrFun (h k) i

theorem lineOfMat_spec {A : Mat} (hA : A.det = 0) (h0 : A ≠ 0) :
    LinearMap.range (Matrix.toLin' A) ≤ (lineOfMat A).submodule := by
  unfold lineOfMat
  split_ifs with h h'
  · exact range_le_of_col hA 0 h
  · exact range_le_of_col hA 1 h'
  · exfalso
    obtain ⟨j, hj⟩ := exists_col_ne_zero h0
    fin_cases j
    · exact h hj
    · exact h' hj

theorem lineOfMat_unique {A : Mat} (hA : A.det = 0) (h0 : A ≠ 0) {l : Line}
    (h : LinearMap.range (Matrix.toLin' A) ≤ l.submodule) : lineOfMat A = l := by
  obtain ⟨j, hj⟩ := exists_col_ne_zero h0
  have h1 := (range_toLin'_le_iff _ _).1 (lineOfMat_spec hA h0) j
  have h2 := (range_toLin'_le_iff _ _).1 h j
  exact (line_eq_of_mem hj h1).symm.trans (line_eq_of_mem hj h2)

theorem lineOfMat_eq_col {A : Mat} (hA : A.det = 0) (j : Fin 2) (hj : A.col j ≠ 0) :
    lineOfMat A = Projectivization.mk ℂ (A.col j) hj :=
  lineOfMat_unique hA (fun h => hj (by rw [h]; rfl)) (range_le_of_col hA j hj)

/-- The nonzero matrices of the node. -/
def nodePuncture : TopologicalSpace.Opens Node :=
  ⟨{A | A.val ≠ 0}, isOpen_ne.preimage continuous_subtype_val⟩

/-- The points of the incidence variety off the zero fibre. -/
def columnPuncture : TopologicalSpace.Opens ColumnIncidence :=
  ⟨{p | p.val.1.val ≠ 0}, isOpen_ne.preimage
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))⟩

theorem continuous_col (j : Fin 2) : Continuous fun A : Mat => A.col j := by
  show Continuous fun A : Mat => fun i => A i j
  exact continuous_pi fun i => continuous_id.matrix_elem i j

theorem continuous_lineOfMat_puncture : Continuous fun A : nodePuncture => lineOfMat A.val.val := by
  rw [continuous_iff_continuousAt]
  intro A
  obtain ⟨j, hj⟩ := exists_col_ne_zero A.property
  let O : Set nodePuncture := {B | B.val.val.col j ≠ 0}
  have hO : IsOpen O := isOpen_ne.preimage
    ((continuous_col j).comp (continuous_subtype_val.comp continuous_subtype_val))
  have hc : ContinuousOn (fun A : nodePuncture => lineOfMat A.val.val) O := by
    rw [continuousOn_iff_continuous_restrict]
    have : O.domRestrict (fun A : nodePuncture => lineOfMat A.val.val) =
        fun B : O => Projectivization.mk ℂ (B.val.val.val.col j) B.property :=
      funext fun B => lineOfMat_eq_col B.val.val.property j B.property
    rw [this]
    exact continuous_projMk ((continuous_col j).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))) _
  exact hc.continuousAt (hO.mem_nhds hj)

/-- Off the zero fibre the resolution is a homeomorphism. -/
def puncturedColumnInverse : {e : nodePuncture ≃ₜ columnPuncture //
    (∀ A, columnProjection (e A).val = A.val) ∧ ∀ p, e.symm p = ⟨columnProjection p.val,p.property⟩} :=
  ⟨{ toFun := fun A => ⟨⟨(A.val, lineOfMat A.val.val), lineOfMat_spec A.val.property A.property⟩,
        A.property⟩
     invFun := fun p => ⟨columnProjection p.val, p.property⟩
     left_inv := fun _ => rfl
     right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
       (lineOfMat_unique p.val.val.1.property p.property p.val.property)))
     continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
       (continuous_subtype_val.prodMk continuous_lineOfMat_puncture) _) _
     continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).comp
       continuous_subtype_val) _ },
   fun _ => rfl, fun _ => rfl⟩

end PuncturedInverse

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section PuncturedCharts

/-- The point of the incidence variety over a nonzero matrix of the node. -/
def columnLiftOf (A : Node) (hA : A.val ≠ 0) : ColumnIncidence :=
  ⟨(A, lineOfMat A.val), lineOfMat_spec A.property hA⟩

theorem columnLiftOf_eq (A : Node) (hA : A.val ≠ 0) (q : ColumnIncidence) (hq : q.val.1 = A) :
    columnLiftOf A hA = q := by
  apply Subtype.ext; apply Prod.ext hq.symm
  show lineOfMat A.val = q.val.2
  exact lineOfMat_unique A.property hA (hq ▸ q.property)

theorem col_ne_zero_of_entry {A : Mat} {i k : Fin 2} (h : A i k ≠ 0) : A.col k ≠ 0 :=
  fun hc => h (congrFun hc i)

theorem projectiveSouth_eq_mk {v : Fin 2 → ℂ} (hv : v 0 ≠ 0) :
    projectiveSouth (v 1 / v 0) = Projectivization.mk ℂ v (fun h => hv (congrFun h 0)) := by
  rw [projectiveSouth, projMk_eq_projMk_iff]
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> field_simp

theorem projectiveNorth_eq_mk {v : Fin 2 → ℂ} (hv : v 1 ≠ 0) :
    projectiveNorth (v 0 / v 1) = Projectivization.mk ℂ v (fun h => hv (congrFun h 1)) := by
  rw [projectiveNorth, projMk_eq_projMk_iff]
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> field_simp

theorem lift_chart₀₀ (A : Node) (h : A.val 0 0 ≠ 0) (hA : A.val ≠ 0) :
    columnNorth ![A.val 1 0 / A.val 0 0, A.val 0 0, A.val 0 1] = columnLiftOf A hA := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  symm; apply columnLiftOf_eq
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [columnNorth, columnMatrix₀] <;> field_simp
  linear_combination -hd

theorem lift_chart₀₁ (A : Node) (h : A.val 0 1 ≠ 0) (hA : A.val ≠ 0) :
    columnNorth ![A.val 1 1 / A.val 0 1, A.val 0 0, A.val 0 1] = columnLiftOf A hA := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  symm; apply columnLiftOf_eq
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [columnNorth, columnMatrix₀] <;> field_simp
  linear_combination hd

theorem lift_chart₁₀ (A : Node) (h : A.val 1 0 ≠ 0) (hA : A.val ≠ 0) :
    columnSouth ![A.val 0 0 / A.val 1 0, A.val 1 0, A.val 1 1] = columnLiftOf A hA := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  symm; apply columnLiftOf_eq
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [columnSouth, columnMatrix₁] <;> field_simp
  linear_combination hd

theorem lift_chart₁₁ (A : Node) (h : A.val 1 1 ≠ 0) (hA : A.val ≠ 0) :
    columnSouth ![A.val 0 1 / A.val 1 1, A.val 1 0, A.val 1 1] = columnLiftOf A hA := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  symm; apply columnLiftOf_eq
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [columnSouth, columnMatrix₁] <;> field_simp
  linear_combination -hd

open Classical in
theorem chart_pullback_contDiffOn (φ : (Fin 3 → ℂ) → ColumnIncidence)
    (hφ : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts φ)
    (U : Opens ColumnIncidence) (f : U → ℂ)
    (hf : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f) :
    ContDiffOn ℂ 1 (fun x => if hx : φ x ∈ U then f ⟨φ x, hx⟩ else 0) (φ ⁻¹' U) := by
  classical
  letI := columnAtlas.charts
  haveI := columnAtlas.manifold
  let O : Opens (Fin 3 → ℂ) := ⟨φ ⁻¹' U, U.isOpen.preimage hφ.continuous⟩
  let T : (Fin 3 → ℂ) → ℂ := fun x => if hx : φ x ∈ U then f ⟨φ x, hx⟩ else 0
  have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
      (fun w : O => (⟨φ w.val, w.property⟩ : U)) :=
    (ComplexManifold.holomorphic_into_open_iff U _).2 (hφ.comp contMDiff_subtype_val)
  have hres : (fun w : O => T w.val) = f ∘ fun w : O => (⟨φ w.val, w.property⟩ : U) :=
    funext fun w => dif_pos w.property
  have hc' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun w : O => T w.val) := by
    rw [hres]; exact hf.comp hρ
  show ContDiffOn ℂ 1 T O
  intro w hw
  have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun w : O => T w.val) ⟨w, hw⟩ := hc' _
  rw [contMDiffAt_subtype_iff] at h1
  exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt

open Classical in
theorem puncture_extension_of_chart (φ : (Fin 3 → ℂ) → ColumnIncidence)
    (hφ : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts φ)
    (S : Set Mat) (hS : IsOpen S) (κ : Mat → (Fin 3 → ℂ)) (hκ : ContDiffOn ℂ 1 κ S)
    (hid : ∀ (A : Node) (hA : A.val ≠ 0), A.val ∈ S → φ (κ A.val) = columnLiftOf A hA)
    (U : Opens ColumnIncidence) (f : U → ℂ)
    (hf : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f)
    (A₀ : Node) (hA₀ : A₀.val ≠ 0) (hS₀ : A₀.val ∈ S) (hU₀ : columnLiftOf A₀ hA₀ ∈ U) :
    ∃ W : Set Mat, IsOpen W ∧ A₀.val ∈ W ∧ ∃ g : Mat → ℂ, ContDiffOn ℂ 1 g W ∧
      ∀ (A : Node) (hA : A.val ≠ 0) (hAU : columnLiftOf A hA ∈ U), A.val ∈ W →
        g A.val = f ⟨columnLiftOf A hA, hAU⟩ := by
  classical
  letI := columnAtlas.charts
  have hT := chart_pullback_contDiffOn φ hφ U f hf
  have hO : IsOpen (φ ⁻¹' U) := U.isOpen.preimage
    (show ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 φ from hφ).continuous
  refine ⟨S ∩ κ ⁻¹' (φ ⁻¹' U), hκ.continuousOn.isOpen_inter_preimage hS hO, ⟨hS₀, ?_⟩,
    (fun x => if hx : φ x ∈ U then f ⟨φ x, hx⟩ else 0) ∘ κ,
    hT.comp (hκ.mono inter_subset_left) (fun _ h => h.2), fun A hA hAU hAW => ?_⟩
  · show φ (κ A₀.val) ∈ U
    rw [hid A₀ hA₀ hS₀]; exact hU₀
  · have hm : φ (κ A.val) ∈ U := hAW.2
    show (if hx : φ (κ A.val) ∈ U then f ⟨φ (κ A.val), hx⟩ else 0) = _
    rw [dif_pos hm]
    exact congrArg f (Subtype.ext (hid A hA hAW.1))

theorem contDiffOn_ratio (a b c d : Fin 2) :
    ContDiffOn ℂ 1 (fun A : Mat => (![A a b / A c d, A c 0, A c 1] : Fin 3 → ℂ))
      {A : Mat | A c d ≠ 0} := by
  refine contDiffOn_pi.2 fun m => ?_
  have he : ∀ i j : Fin 2, ContDiffOn ℂ 1 (fun A : Mat => A i j) {A : Mat | A c d ≠ 0} :=
    fun i j => ((contDiff_entry i j).of_le le_top).contDiffOn
  fin_cases m
  · exact (he a b).div (he c d) fun A h => h
  · exact he _ 0
  · exact he _ 1

end PuncturedCharts

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section PuncturedIso

attribute [local instance] matSelfCharted

theorem node_localExtension (U : Opens ColumnIncidence) (f : U → ℂ)
    (hf : letI := columnAtlas.charts; ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f)
    (A₀ : Node) (hA₀ : A₀.val ≠ 0) (hU₀ : columnLiftOf A₀ hA₀ ∈ U) :
    ∃ W : Set Mat, IsOpen W ∧ A₀.val ∈ W ∧ ∃ g : Mat → ℂ, ContDiffOn ℂ 1 g W ∧
      ∀ (A : Node) (hA : A.val ≠ 0) (hAU : columnLiftOf A hA ∈ U), A.val ∈ W →
        g A.val = f ⟨columnLiftOf A hA, hAU⟩ := by
  have hS : ∀ i j : Fin 2, IsOpen {A : Mat | A i j ≠ 0} := fun i j =>
    isOpen_ne.preimage (contDiff_entry i j).continuous
  have hentry : ∃ i k : Fin 2, A₀.val i k ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_col_ne_zero hA₀
    by_contra hc; push_neg at hc
    exact hk (funext fun i => hc i k)
  obtain ⟨i, k, hik⟩ := hentry
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · exact puncture_extension_of_chart columnNorth columnNorth_holomorphic _ (hS 0 0) _
      (contDiffOn_ratio 1 0 0 0) (fun A hA hS => lift_chart₀₀ A hS hA) U f hf A₀ hA₀ hik hU₀
  · exact puncture_extension_of_chart columnNorth columnNorth_holomorphic _ (hS 0 1) _
      (contDiffOn_ratio 1 1 0 1) (fun A hA hS => lift_chart₀₁ A hS hA) U f hf A₀ hA₀ hik hU₀
  · exact puncture_extension_of_chart columnSouth columnSouth_holomorphic _ (hS 1 0) _
      (contDiffOn_ratio 0 0 1 0) (fun A hA hS => lift_chart₁₀ A hS hA) U f hf A₀ hA₀ hik hU₀
  · exact puncture_extension_of_chart columnSouth columnSouth_holomorphic _ (hS 1 1) _
      (contDiffOn_ratio 0 1 1 1) (fun A hA hS => lift_chart₁₁ A hS hA) U f hf A₀ hA₀ hik hU₀

/-- **Off the zero fibre the resolution is an isomorphism of reduced spaces.** -/
def puncturedColumnIso : {e : ReducedAnalytic.EvaluatedIso (nodeEvaluated.restrict nodePuncture)
    ((ReducedAnalytic.manifoldEvaluated columnAtlas).restrict columnPuncture) //
      ∀ A, e.iso.hom.base A = puncturedColumnInverse.val A} := by
  classical
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    nodePuncture
  let mB := restrictModel (manifoldModel columnAtlas) columnPuncture
  let h := puncturedColumnInverse.val
  let FUc : Opens ((manifoldEvaluated columnAtlas).restrict columnPuncture).Space ⥤
      Opens (manifoldEvaluated columnAtlas).Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (columnPuncture.isOpen.isOpenEmbedding_subtypeVal
        (X := (manifoldEvaluated columnAtlas).Space)).isOpenMap
  let FUn : Opens (nodeEvaluated.restrict nodePuncture).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (nodePuncture.isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl⟩
  · intro V s
    letI := columnAtlas.charts
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict nodePuncture).Space)
      (Y := ((manifoldEvaluated columnAtlas).restrict columnPuncture).Space) h).hom).obj V
    let Uc : Opens ColumnIncidence := FUc.obj V
    let f : Uc → ℂ := (manifoldModel columnAtlas).val Uc s
    have hf : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ f := s.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hz0 : ∀ z : FUn.obj P, z.val.val ≠ 0 := fun z => by
      obtain ⟨a, _, ha⟩ := z.property
      rw [← ha]; exact a.property
    have hzU : ∀ z : FUn.obj P, columnLiftOf z.val (hz0 z) ∈ Uc := fun z => by
      obtain ⟨a, haP, ha⟩ := z.property
      have : a = ⟨z.val, hz0 z⟩ := Subtype.ext ha
      subst this
      exact ⟨h ⟨z.val, hz0 z⟩, haP, rfl⟩
    let tf : FUn.obj P → ℂ := fun z => f ⟨columnLiftOf z.val (hz0 z), hzU z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FUn.obj P) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := node_localExtension Uc f hf z.val (hz0 z) (hzU z)
      exact ⟨W, hW, hzW, g, hg, fun z' hz' => he z'.val (hz0 z') (hzU z') hz'⟩
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    letI := columnAtlas.charts
    haveI := columnAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict nodePuncture).Space)
      (Y := ((manifoldEvaluated columnAtlas).restrict columnPuncture).Space) h).hom).obj V
    let Uc : Opens ColumnIncidence := FUc.obj V
    have hq : ∀ q : Uc, q.val ∈ columnPuncture := fun q => by
      obtain ⟨a, _, ha⟩ := q.property
      rw [← ha]; exact a.property
    have hqP : ∀ q : Uc, columnProjection q.val ∈ FUn.obj P := fun q => by
      obtain ⟨a, haV, ha⟩ := q.property
      refine ⟨h.symm a, ?_, ?_⟩
      · show h (h.symm a) ∈ V
        have := h.apply_symm_apply a
        exact this ▸ haV
      · show columnProjection a.val = columnProjection q.val
        rw [← ha]; rfl
    let sf : Uc → ℂ := fun q => t.val ⟨columnProjection q.val, hqP q⟩
    have hmat : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun q : ColumnIncidence => q.val.1.val) :=
      contMDiff_fst.comp columnInclusion_holomorphic
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 sf := by
      intro y
      obtain ⟨W, hW, hyW, g, hg, he⟩ := t.property ⟨columnProjection y.val, hqP y⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : Uc => g y'.val.val.1.val) y :=
        ((hg.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((hmat y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : Uc | y'.val.val.1.val ∈ W} :=
        hW.preimage (hmat.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨columnProjection y'.val, hqP y'⟩ hy').symm
    exact ⟨by exact ⟨sf, contMDiff_infty_of_one hsm⟩, rfl⟩

end PuncturedIso

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

theorem columnZero_mfderiv_injective :
    letI := columnAtlas.charts
    ∀ l : Line, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) columnZero l) := by
  intro l
  let _ := columnAtlas.charts
  have _ := columnAtlas.manifold
  let _ := twoChartAtlas.charts
  have _ := twoChartAtlas.manifold
  have hcz : columnZero = columnHomeo ∘ zeroSection := (funext columnHomeo_zeroSection).symm
  have h1 : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) zeroSection l :=
    (zeroSection_spec.2.1 l).mdifferentiableAt one_ne_zero
  have hh : ContMDiff 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 columnHomeo := columnHomeo_bihol.1
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) columnHomeo (zeroSection l) :=
    (hh _).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp l h2 h1
  have hb := bijective_mfderiv_of_injective rfl columnHomeo hh columnHomeo.injective (zeroSection l)
  intro u v huv
  rw [hcz] at huv
  have := DFunLike.congr_fun hc u
  have := DFunLike.congr_fun hc v
  apply zeroSection_mfderiv_injective l
  apply hb.1
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc]
  exact huv

theorem columnComplexSmallness :
    letI := columnAtlas.charts
    ∀ l : Line, Module.finrank ℂ ((Fin 3 → ℂ) ⧸
      LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) columnZero l).toLinearMap) = 2 := by
  intro l
  let _ := columnAtlas.charts
  have hinj := columnZero_mfderiv_injective l
  let D : ℂ →L[ℂ] (Fin 3 → ℂ) := by exact mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) columnZero l
  show Module.finrank ℂ ((Fin 3 → ℂ) ⧸ LinearMap.range D.toLinearMap) = 2
  have hinj' : Injective D := hinj
  have hr := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj'
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range D.toLinearMap)
  rw [hr, Module.finrank_self, Module.finrank_fin_fun] at hq
  omega

end ComplexGeometry.Conifold

namespace ComplexGeometry.ReducedAnalytic

open CategoryTheory Opposite TopologicalSpace

section IsoCalculus

/-- The inverse isomorphism of evaluated spaces. -/
def EvaluatedIso.symm {A B : EvaluatedSpace} (e : EvaluatedIso A B) : EvaluatedIso B A where
  iso := e.iso.symm
  evaluation_hom := e.evaluation_inv
  evaluation_inv := e.evaluation_hom

/-- The composite of isomorphisms of evaluated spaces. -/
def EvaluatedIso.trans {A B C : EvaluatedSpace} (e : EvaluatedIso A B) (f : EvaluatedIso B C) :
    EvaluatedIso A C :=
  EvaluatedIso.ofHom A C (e.iso ≪≫ f.iso) fun x a => by
    have h := AlgebraicGeometry.LocallyRingedSpace.stalkMap_comp e.iso.hom f.iso.hom x
    have h2 := congrArg (fun g => g.hom a) h
    simp only [CommRingCat.hom_comp] at h2
    refine (congrArg (A.evaluate x) (show _ = _ from h2)).trans ?_
    exact (e.evaluation_hom x _).trans (f.evaluation_hom _ a)

theorem EvaluatedIso.trans_base {A B C : EvaluatedSpace} (e : EvaluatedIso A B)
    (f : EvaluatedIso B C) (x : A.Space) :
    (e.trans f).iso.hom.base x = f.iso.hom.base (e.iso.hom.base x) := rfl

theorem EvaluatedIso.symm_base {A B : EvaluatedSpace} (e : EvaluatedIso A B) (x : B.Space) :
    e.symm.iso.hom.base x = e.iso.inv.base x := rfl

theorem EvaluatedIso.inv_hom_base {A B : EvaluatedSpace} (e : EvaluatedIso A B) (y : B.Space) :
    e.iso.hom.base (e.iso.inv.base y) = y := by simp

theorem EvaluatedIso.hom_inv_base {A B : EvaluatedSpace} (e : EvaluatedIso A B) (x : A.Space) :
    e.iso.inv.base (e.iso.hom.base x) = x := by simp

/-- The underlying homeomorphism of an isomorphism of evaluated spaces. -/
def EvaluatedIso.homeo {A B : EvaluatedSpace} (e : EvaluatedIso A B) : A.Space ≃ₜ B.Space where
  toFun := e.iso.hom.base
  invFun := e.iso.inv.base
  left_inv := e.hom_inv_base
  right_inv := e.inv_hom_base
  continuous_toFun := e.iso.hom.base.hom.continuous
  continuous_invFun := e.iso.inv.base.hom.continuous

/-- Sections pulled back along an isomorphism are composites, read through function models. -/
theorem EvaluatedIso.model_hom {A B : EvaluatedSpace} (e : EvaluatedIso A B) (mA : FunctionModel A)
    (mB : FunctionModel B) (V : Opens B.Space) (s : B.ringed.presheaf.obj (op V)) :
    mA.val _ (e.iso.hom.c.app (op V) s) = fun y => mB.val V s ⟨e.iso.hom.base y.val, y.property⟩ := by
  funext y
  have h1 := mA.evaluate _ y.val y.property (e.iso.hom.c.app (op V) s)
  rw [e.hom_value V y.val y.property s] at h1
  exact h1.symm.trans (mB.evaluate V _ y.property s)

theorem EvaluatedIso.model_inv {A B : EvaluatedSpace} (e : EvaluatedIso A B) (mA : FunctionModel A)
    (mB : FunctionModel B) (V : Opens A.Space) (t : A.ringed.presheaf.obj (op V)) :
    mB.val _ (e.iso.inv.c.app (op V) t) = fun y => mA.val V t ⟨e.iso.inv.base y.val, y.property⟩ :=
  e.symm.model_hom mB mA V t

/-- The restriction of an isomorphism of evaluated spaces with function models to an open set and
its preimage. -/
def EvaluatedIso.restrictModels {A B : EvaluatedSpace} (e : EvaluatedIso A B)
    (mA : FunctionModel A) (mB : FunctionModel B) (V : Opens B.Space) :
    EvaluatedIso (A.restrict ((Opens.map e.iso.hom.base).obj V)) (B.restrict V) := by
  let U : Opens A.Space := (Opens.map e.iso.hom.base).obj V
  let h' : U ≃ₜ V := e.homeo.subtype (fun x => Iff.rfl)
  let FU : Opens (A.restrict U).Space ⥤ Opens A.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (U.isOpen.isOpenEmbedding_subtypeVal (X := A.Space)).isOpenMap
  let FV : Opens (B.restrict V).Space ⥤ Opens B.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (V.isOpen.isOpenEmbedding_subtypeVal (X := B.Space)).isOpenMap
  have hU : ∀ W : Opens (B.restrict V).Space,
      FU.obj ((Opens.map (TopCat.isoOfHomeo (X := (A.restrict U).Space)
        (Y := (B.restrict V).Space) h').hom).obj W) =
        (Opens.map e.iso.hom.base).obj (FV.obj W) := fun W => by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨h' u, hu, rfl⟩
    · rintro ⟨v, hv, hva⟩
      have ha : a ∈ U := by
        show e.iso.hom.base a ∈ V
        rw [← hva]; exact v.property
      refine ⟨⟨a, ha⟩, ?_, rfl⟩
      show h' ⟨a, ha⟩ ∈ W
      have : h' ⟨a, ha⟩ = v := Subtype.ext hva.symm
      rw [this]; exact hv
  have hV : ∀ W : Opens (B.restrict V).Space,
      FV.obj W = (Opens.map e.iso.inv.base).obj (FU.obj ((Opens.map (TopCat.isoOfHomeo
        (X := (A.restrict U).Space) (Y := (B.restrict V).Space) h').hom).obj W)) := fun W => by
    rw [hU W]
    ext b
    show b ∈ FV.obj W ↔ e.iso.hom.base (e.iso.inv.base b) ∈ FV.obj W
    rw [e.inv_hom_base]
  refine EvaluatedIso.ofModels (restrictModel mA U) (restrictModel mB V) h' ?_ ?_
  · intro W s
    let t₀ := e.iso.hom.c.app (op (FV.obj W)) s
    refine ⟨A.ringed.presheaf.map (homOfLE (le_of_eq (hU W))).op t₀, ?_⟩
    funext y
    have h1 := congrFun (mA.restrict (homOfLE (le_of_eq (hU W))) t₀) ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
    have h2 := congrFun (e.model_hom mA mB (FV.obj W) s) ⟨y.val.val, (le_of_eq (hU W)) ⟨y.val, y.property, rfl⟩⟩
    exact h1.trans h2
  · intro W t
    let s₀ := e.iso.inv.c.app (op (FU.obj ((Opens.map (TopCat.isoOfHomeo
      (X := (A.restrict U).Space) (Y := (B.restrict V).Space) h').hom).obj W))) t
    refine ⟨B.ringed.presheaf.map (homOfLE (le_of_eq (hV W))).op s₀, ?_⟩
    funext y
    have h1 := congrFun (mB.restrict (homOfLE (le_of_eq (hV W))) s₀)
      ⟨(h' y.val).val, ⟨h' y.val, y.property, rfl⟩⟩
    have h2 := congrFun (e.model_inv mA mB _ t)
      ⟨(h' y.val).val, (le_of_eq (hV W)) ⟨h' y.val, y.property, rfl⟩⟩
    refine Eq.trans ?_ (h1.trans h2).symm
    show mA.val _ t ⟨y.val.val, _⟩ = mA.val _ t ⟨e.iso.inv.base (e.iso.hom.base y.val.val), _⟩
    exact congrArg (mA.val _ t) (Subtype.ext (e.hom_inv_base y.val.val).symm)

theorem EvaluatedIso.restrictModels_base {A B : EvaluatedSpace} (e : EvaluatedIso A B)
    (mA : FunctionModel A) (mB : FunctionModel B) (V : Opens B.Space)
    (x : (A.restrict ((Opens.map e.iso.hom.base).obj V)).Space) :
    ((e.restrictModels mA mB V).iso.hom.base x).val = e.iso.hom.base x.val := rfl

end IsoCalculus

theorem smooth_of_iso {A B : EvaluatedSpace} (e : EvaluatedIso A B) (mA : FunctionModel A)
    (mB : FunctionModel B) {d : ℕ} {x : A.Space} (h : Smooth B d (e.iso.hom.base x)) :
    Smooth A d x := by
  obtain ⟨U, hxU, Ω, ⟨f⟩⟩ := h
  exact ⟨(Opens.map e.iso.hom.base).obj U, hxU, Ω, ⟨(e.restrictModels mA mB U).trans f⟩⟩

section LinearSubset

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A continuous linear isomorphism carrying `Z` onto `W` is an isomorphism of the reduced
subsets. -/
def linearSubsetIso (L : E ≃L[ℂ] F) (Z : Set E) (W : Set F) (hZW : ∀ z, z ∈ Z ↔ L z ∈ W) :
    EvaluatedIso (evaluatedSubset Z) (evaluatedSubset W) := by
  classical
  let h : Z ≃ₜ W := L.toHomeomorph.subtype hZW
  refine EvaluatedIso.ofModels (subsetModel Z) (subsetModel W) h ?_ ?_
  · intro V s
    refine ⟨⟨fun y => s.val ⟨h y.val, y.property⟩, fun y => ?_⟩, rfl⟩
    obtain ⟨W₀, hW₀, hyW₀, g, hg, he⟩ := s.property ⟨h y.val, y.property⟩
    exact ⟨L ⁻¹' W₀, hW₀.preimage L.continuous, hyW₀, g ∘ L,
      hg.comp (L.contDiff.of_le le_top).contDiffOn (fun _ h => h),
      fun y' hy' => he ⟨h y'.val, y'.property⟩ hy'⟩
  · intro V t
    have hmem : ∀ w : V, h.symm w.val ∈ (Opens.map (TopCat.isoOfHomeo
        (X := (evaluatedSubset Z).Space) (Y := (evaluatedSubset W).Space) h).hom).obj V :=
      fun w => by
        show h (h.symm w.val) ∈ V
        have e1 : h (h.symm w.val) = w.val := h.apply_symm_apply w.val
        rw [e1]; exact w.property
    refine ⟨⟨fun w => t.val ⟨h.symm w.val, hmem w⟩, fun w => ?_⟩, ?_⟩
    · obtain ⟨W₀, hW₀, hwW₀, g, hg, he⟩ := t.property ⟨h.symm w.val, hmem w⟩
      exact ⟨L.symm ⁻¹' W₀, hW₀.preimage L.symm.continuous, hwW₀, g ∘ L.symm,
        hg.comp (L.symm.contDiff.of_le le_top).contDiffOn (fun _ h => h),
        fun w' hw' => he ⟨h.symm w'.val, hmem w'⟩ hw'⟩
    · funext y
      show t.val y = t.val ⟨h.symm (h y.val), _⟩
      exact congrArg t.val (Subtype.ext (h.symm_apply_apply y.val).symm)

theorem linearSubsetIso_base (L : E ≃L[ℂ] F) (Z : Set E) (W : Set F) (hZW : ∀ z, z ∈ Z ↔ L z ∈ W)
    (z : (evaluatedSubset Z).Space) :
    ((linearSubsetIso L Z W hZW).iso.hom.base z).val = L z.val := rfl

theorem linearSubsetIso_inv_base (L : E ≃L[ℂ] F) (Z : Set E) (W : Set F)
    (hZW : ∀ z, z ∈ Z ↔ L z ∈ W) (w : (evaluatedSubset W).Space) :
    ((linearSubsetIso L Z W hZW).iso.inv.base w).val = L.symm w.val := rfl

end LinearSubset

end ComplexGeometry.ReducedAnalytic

namespace ComplexGeometry.Conifold

open ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The substitution `y ↦ [[y₀ + i y₁, y₂ + i y₃], [-y₂ + i y₃, y₀ - i y₁]]`. -/
def quadraticSubstitution (y : Fin 4 → ℂ) : Mat :=
  !![y 0 + Complex.I*y 1,y 2 + Complex.I*y 3;-y 2 + Complex.I*y 3,y 0 - Complex.I*y 1]

/-- The inverse substitution. -/
def quadraticSubstitutionInv (A : Mat) : Fin 4 → ℂ :=
  ![(A 0 0+A 1 1)/2,(A 0 0-A 1 1)/(2*Complex.I),(A 0 1-A 1 0)/2,(A 0 1+A 1 0)/(2*Complex.I)]

/-- The substitution as a linear isomorphism. -/
def quadraticLinearEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] Mat where
  toFun := quadraticSubstitution
  invFun := quadraticSubstitutionInv
  left_inv y := by
    funext i
    fin_cases i <;> simp [quadraticSubstitution, quadraticSubstitutionInv] <;> field_simp <;> ring_nf
  right_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadraticSubstitution, quadraticSubstitutionInv] <;>
      field_simp <;> ring_nf
  map_add' y y' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadraticSubstitution] <;> ring
  map_smul' c y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadraticSubstitution] <;> ring

theorem determinantSubstitution (y : Fin 4 → ℂ) : (quadraticLinearEquiv y).det = ∑ i, y i ^ 2 := by
  show (quadraticSubstitution y).det = _
  rw [Matrix.det_fin_two]
  simp [quadraticSubstitution, Fin.sum_univ_four]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The quadric `y₀² + y₁² + y₂² + y₃² = 0`. -/
def quadraticHypersurface : Set (Fin 4 → ℂ) := {y | ∑ i, y i ^ 2 = 0}

/-- **The node is the quadric cone**, as reduced spaces. -/
def quadraticReducedIso : {e : ReducedAnalytic.EvaluatedIso
    (ReducedAnalytic.evaluatedSubset quadraticHypersurface) nodeEvaluated //
    (∀ y, (e.iso.hom.base y).val = quadraticSubstitution y.val) ∧
    ∀ A, (e.iso.inv.base A).val = quadraticSubstitutionInv A.val} :=
  ⟨linearSubsetIso quadraticLinearEquiv.toContinuousLinearEquiv quadraticHypersurface
    {A : Mat | A.det = 0} (fun y => by
      show _ ↔ (quadraticLinearEquiv y).det = 0
      rw [determinantSubstitution]; rfl), fun _ => rfl, fun _ => rfl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section NodeCharts

/-- The open subset of the node lying in `S`. -/
def nodeOpen (S : Set Mat) (hS : IsOpen S) : Opens nodeEvaluated.Space :=
  ⟨{A | A.val ∈ S}, hS.preimage continuous_subtype_val⟩

variable (S : Set Mat) (hS : IsOpen S) (Ω : Opens (Fin 3 → ℂ)) (κ : Mat → Fin 3 → ℂ)
  (ψ : (Fin 3 → ℂ) → Mat) (hκ : ContDiffOn ℂ 1 κ S) (hψ : ContDiff ℂ ⊤ ψ)
  (hψΩ : ∀ x ∈ Ω, ψ x ∈ S ∧ (ψ x).det = 0) (hκΩ : ∀ A : Mat, A.det = 0 → A ∈ S → κ A ∈ Ω)
  (hψκ : ∀ A : Mat, A.det = 0 → A ∈ S → ψ (κ A) = A) (hκψ : ∀ x ∈ Ω, κ (ψ x) = x)

include hκ hψ hψκ hκψ in
/-- A chart of the node: a homeomorphism of an open subset with an open subset of `ℂ³` given by
holomorphic maps in both directions. -/
def nodeChartHomeo : (nodeEvaluated.restrict (nodeOpen S hS)).Space ≃ₜ Ω where
  toFun A := ⟨κ A.val.val, hκΩ _ A.val.property A.property⟩
  invFun x := ⟨⟨ψ x.val, (hψΩ x.val x.property).2⟩, (hψΩ x.val x.property).1⟩
  left_inv A := Subtype.ext (Subtype.ext (hψκ _ A.val.property A.property))
  right_inv x := Subtype.ext (hκψ _ x.property)
  continuous_toFun := Continuous.subtype_mk (hκ.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun A => A.property) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (hψ.continuous.comp continuous_subtype_val) _) _

include hκ hψ hψκ hκψ in
/-- A chart of the node as an isomorphism of reduced spaces. -/
def nodeChartIso : EvaluatedIso (nodeEvaluated.restrict (nodeOpen S hS))
    (evaluatedSubset (Ω : Set (Fin 3 → ℂ))) := by
  classical
  let h := nodeChartHomeo S hS Ω κ ψ hκ hψ hψΩ hκΩ hψκ hκψ
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    (nodeOpen S hS)
  let mB := subsetModel (Ω : Set (Fin 3 → ℂ))
  let FU : Opens (nodeEvaluated.restrict (nodeOpen S hS)).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((nodeOpen S hS).isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  refine EvaluatedIso.ofModels mA mB h ?_ ?_
  · intro V s
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeOpen S hS)).Space)
      (Y := (evaluatedSubset (Ω : Set (Fin 3 → ℂ))).Space) h).hom).obj V
    have hpt : ∀ z : FU.obj P, ∃ a : (nodeEvaluated.restrict (nodeOpen S hS)).Space,
        a ∈ P ∧ a.val = z.val := fun z => z.property
    have hzS : ∀ z : FU.obj P, z.val.val ∈ S := fun z => by
      obtain ⟨a, _, ha⟩ := hpt z; rw [← ha]; exact a.property
    have hmem : ∀ z : FU.obj P,
        (⟨κ z.val.val, hκΩ _ z.val.property (hzS z)⟩ : Ω) ∈ V := fun z => by
      obtain ⟨a, ha, haz⟩ := hpt z
      have : h a = ⟨κ z.val.val, hκΩ _ z.val.property (hzS z)⟩ :=
        Subtype.ext (congrArg (fun w : nodeEvaluated.Space => κ w.val) haz)
      exact this ▸ ha
    let tf : FU.obj P → ℂ := fun z => s.val ⟨⟨κ z.val.val, hκΩ _ z.val.property (hzS z)⟩, hmem z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FU.obj P) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := s.property
        ⟨⟨κ z.val.val, hκΩ _ z.val.property (hzS z)⟩, hmem z⟩
      exact ⟨S ∩ κ ⁻¹' W, hκ.continuousOn.isOpen_inter_preimage hS hW, ⟨hzS z, hzW⟩, g ∘ κ,
        hg.comp (hκ.mono inter_subset_left) (fun _ h => h.2),
        fun z' hz' => he ⟨⟨κ z'.val.val, hκΩ _ z'.val.property (hzS z')⟩, hmem z'⟩ hz'.2⟩
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeOpen S hS)).Space)
      (Y := (evaluatedSubset (Ω : Set (Fin 3 → ℂ))).Space) h).hom).obj V
    have hP : ∀ w : V, h.symm w.val ∈ P := fun w => by
      show h (h.symm w.val) ∈ V
      have e1 : h (h.symm w.val) = w.val := h.apply_symm_apply w.val
      rw [e1]; exact w.property
    let pt : V → FU.obj P := fun w => ⟨(h.symm w.val).val, ⟨_, hP w, rfl⟩⟩
    let tv : FU.obj P → ℂ := fun z => t.val z
    let sf : V → ℂ := fun w => tv (pt w)
    have hsf : sf ∈ sectionRing (Ω : Set (Fin 3 → ℂ)) V := fun w => by
      obtain ⟨W, hW, hwW, g, hg, he⟩ := t.property (pt w)
      exact ⟨ψ ⁻¹' W, hW.preimage hψ.continuous, hwW, g ∘ ψ,
        hg.comp (hψ.of_le le_top).contDiffOn (fun _ h => h), fun w' hw' => he (pt w') hw'⟩
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show tv ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ = tv (pt ⟨h y.val, y.property⟩)
    refine congrArg tv (Subtype.ext ?_)
    show y.val.val = (h.symm (h y.val)).val
    rw [h.symm_apply_apply]

end NodeCharts

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

theorem entry_open (i j : Fin 2) : IsOpen {A : Mat | A i j ≠ 0} :=
  isOpen_ne.preimage (contDiff_entry i j).continuous

theorem coord_open (k : Fin 3) : IsOpen {x : Fin 3 → ℂ | x k ≠ 0} :=
  isOpen_ne.preimage (continuous_apply k)

theorem ne_zero_of_entry {A : Mat} {i j : Fin 2} (h : A i j ≠ 0) : A ≠ 0 :=
  fun hA => h (by rw [hA]; rfl)

theorem smoothNodeAwayZero (A : Node) (hA : A.val ≠ 0) :
    ReducedAnalytic.Smooth nodeEvaluated 3 A := by
  have hentry : ∃ i k : Fin 2, A.val i k ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_col_ne_zero hA
    by_contra hc; push_neg at hc
    exact hk (funext fun i => hc i k)
  obtain ⟨i, k, hik⟩ := hentry
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · refine ⟨nodeOpen _ (entry_open 0 0), hik, ⟨_, coord_open 1⟩, ⟨nodeChartIso _ (entry_open 0 0)
      ⟨_, coord_open 1⟩ _ columnMatrix₀ (contDiffOn_ratio 1 0 0 0) contDiff_columnMatrix₀
      (fun x hx => ⟨hx, columnMatrix₀_det x⟩) (fun B _ hB => hB) (fun B hB hS =>
        congrArg (fun q : ColumnIncidence => q.val.1.val)
          (lift_chart₀₀ ⟨B, hB⟩ hS (ne_zero_of_entry hS))) (fun x hx => ?_)⟩⟩
    funext m; fin_cases m <;> simp [columnMatrix₀]
    exact mul_div_cancel_right₀ _ hx
  · refine ⟨nodeOpen _ (entry_open 0 1), hik, ⟨_, coord_open 2⟩, ⟨nodeChartIso _ (entry_open 0 1)
      ⟨_, coord_open 2⟩ _ columnMatrix₀ (contDiffOn_ratio 1 1 0 1) contDiff_columnMatrix₀
      (fun x hx => ⟨hx, columnMatrix₀_det x⟩) (fun B _ hB => hB) (fun B hB hS =>
        congrArg (fun q : ColumnIncidence => q.val.1.val)
          (lift_chart₀₁ ⟨B, hB⟩ hS (ne_zero_of_entry hS))) (fun x hx => ?_)⟩⟩
    funext m; fin_cases m <;> simp [columnMatrix₀]
    exact mul_div_cancel_right₀ _ hx
  · refine ⟨nodeOpen _ (entry_open 1 0), hik, ⟨_, coord_open 1⟩, ⟨nodeChartIso _ (entry_open 1 0)
      ⟨_, coord_open 1⟩ _ columnMatrix₁ (contDiffOn_ratio 0 0 1 0) contDiff_columnMatrix₁
      (fun x hx => ⟨hx, columnMatrix₁_det x⟩) (fun B _ hB => hB) (fun B hB hS =>
        congrArg (fun q : ColumnIncidence => q.val.1.val)
          (lift_chart₁₀ ⟨B, hB⟩ hS (ne_zero_of_entry hS))) (fun x hx => ?_)⟩⟩
    funext m; fin_cases m <;> simp [columnMatrix₁]
    exact mul_div_cancel_right₀ _ hx
  · refine ⟨nodeOpen _ (entry_open 1 1), hik, ⟨_, coord_open 2⟩, ⟨nodeChartIso _ (entry_open 1 1)
      ⟨_, coord_open 2⟩ _ columnMatrix₁ (contDiffOn_ratio 0 1 1 1) contDiff_columnMatrix₁
      (fun x hx => ⟨hx, columnMatrix₁_det x⟩) (fun B _ hB => hB) (fun B hB hS =>
        congrArg (fun q : ColumnIncidence => q.val.1.val)
          (lift_chart₁₁ ⟨B, hB⟩ hS (ne_zero_of_entry hS))) (fun x hx => ?_)⟩⟩
    funext m; fin_cases m <;> simp [columnMatrix₁]
    exact mul_div_cancel_right₀ _ hx

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The complex structure of the smooth part of the node, transported from the resolution. -/
def puncturedNodeAtlas : Atlas (Fin 3 → ℂ) nodePuncture :=
  ⟨by letI := columnAtlas.charts; exact ManifoldAtlasTransport.chartedSpace puncturedColumnInverse.val.symm, by
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, Fin 3 → ℂ) 1 puncturedColumnInverse.val.symm⟩

theorem puncturedColumnInverse_bihol :
    letI := columnAtlas.charts
    Bihol puncturedNodeAtlas.charts (inferInstance : ChartedSpace (Fin 3 → ℂ) columnPuncture)
      puncturedColumnInverse.val := by
  let _ := columnAtlas.charts
  have := columnAtlas.manifold
  let _ : ChartedSpace (Fin 3 → ℂ) nodePuncture := puncturedNodeAtlas.charts
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := Fin 3 → ℂ)
    puncturedColumnInverse.val.symm
  refine ⟨?_, ?_⟩
  · have h := D.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, hD, Homeomorph.symm_symm] at h
    exact h
  · have h := D.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, hD] at h
    exact h

section PuncturedNodeSheaf

attribute [local instance] matSelfCharted

theorem puncturedNode_matrix_holomorphic :
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun A : nodePuncture => A.val.val) := by
  let _ := columnAtlas.charts
  have := columnAtlas.manifold
  let _ : ChartedSpace (Fin 3 → ℂ) nodePuncture := puncturedNodeAtlas.charts
  have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 puncturedColumnInverse.val :=
    puncturedColumnInverse_bihol.1
  have h2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun q : ColumnIncidence => q.val.1.val) :=
    contMDiff_fst.comp columnInclusion_holomorphic
  exact (h2.comp contMDiff_subtype_val).comp h1

/-- The smooth part of the node with its transported complex structure has the reduced sheaf of
the node. -/
def puncturedNodeSheaf : {e : ReducedAnalytic.EvaluatedIso
    (ReducedAnalytic.manifoldEvaluated puncturedNodeAtlas) (nodeEvaluated.restrict nodePuncture) //
      ∀ x, e.iso.hom.base x = x} := by
  classical
  let mA := manifoldModel puncturedNodeAtlas
  let mB := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    nodePuncture
  let FU : Opens (nodeEvaluated.restrict nodePuncture).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (nodePuncture.isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  let H := puncturedColumnInverse.val
  refine ⟨EvaluatedIso.ofModels mA mB (Homeomorph.refl _) ?_ ?_, fun _ => rfl⟩
  · intro V s
    let _ : ChartedSpace (Fin 3 → ℂ) nodePuncture := puncturedNodeAtlas.charts
    have := puncturedNodeAtlas.manifold
    let U : Opens nodePuncture := (Opens.map (TopCat.isoOfHomeo
      (X := (manifoldEvaluated puncturedNodeAtlas).Space)
      (Y := (nodeEvaluated.restrict nodePuncture).Space) (Homeomorph.refl _)).hom).obj V
    let tf : U → ℂ := fun y => mB.val V s ⟨y.val, y.property⟩
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      intro y
      obtain ⟨W, hW, hyW, g, hg, he⟩ := s.property ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => g y'.val.val.val) y :=
        ((hg.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((puncturedNode_matrix_holomorphic y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | y'.val.val.val ∈ W} :=
        hW.preimage (puncturedNode_matrix_holomorphic.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨y'.val.val, ⟨y'.val, y'.property, rfl⟩⟩ hy').symm
    exact ⟨by exact ⟨tf, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro V t
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    let _ : ChartedSpace (Fin 3 → ℂ) nodePuncture := puncturedNodeAtlas.charts
    have := puncturedNodeAtlas.manifold
    let U : Opens nodePuncture := (Opens.map (TopCat.isoOfHomeo
      (X := (manifoldEvaluated puncturedNodeAtlas).Space)
      (Y := (nodeEvaluated.restrict nodePuncture).Space) (Homeomorph.refl _)).hom).obj V
    let tf : U → ℂ := mA.val _ t
    have ht : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ tf := t.2
      exact h'.of_le (by exact_mod_cast le_top)
    -- the function on the resolution
    let U' : Opens ColumnIncidence := ⟨{q | ∃ hq : q ∈ columnPuncture, H.symm ⟨q, hq⟩ ∈ U}, by
      have hO : IsOpen ((Subtype.val : columnPuncture → ColumnIncidence) '' (H.symm ⁻¹' U)) :=
        columnPuncture.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage H.symm.continuous)
      convert hO using 1
      ext q
      constructor
      · rintro ⟨hq, hU⟩; exact ⟨⟨q, hq⟩, hU, rfl⟩
      · rintro ⟨q', hq', rfl⟩; exact ⟨q'.property, hq'⟩⟩
    let f' : U' → ℂ := fun q => tf ⟨H.symm ⟨q.val, q.property.1⟩, q.property.2⟩
    have hf' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f' := by
      have hH : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 H.symm := puncturedColumnInverse_bihol.2
      have hι : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
          (fun q : U' => (⟨q.val, q.property.1⟩ : columnPuncture)) :=
        (ComplexManifold.holomorphic_into_open_iff columnPuncture _).2 contMDiff_subtype_val
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
          (fun q : U' => (⟨H.symm ⟨q.val, q.property.1⟩, q.property.2⟩ : U)) :=
        (ComplexManifold.holomorphic_into_open_iff U _).2 (hH.comp hι)
      exact ht.comp hρ
    have hz0 : ∀ z : FU.obj V, z.val.val ≠ 0 := fun z => by
      obtain ⟨a, _, ha⟩ := z.property
      rw [← ha]; exact a.property
    have hzV : ∀ z : FU.obj V, (⟨z.val, hz0 z⟩ : nodePuncture) ∈ V := fun z => by
      obtain ⟨a, haV, ha⟩ := z.property
      have : a = ⟨z.val, hz0 z⟩ := Subtype.ext ha
      exact this ▸ haV
    have hlift : ∀ z : FU.obj V, columnLiftOf z.val (hz0 z) ∈ U' := fun z =>
      ⟨hz0 z, by
        have : H.symm ⟨columnLiftOf z.val (hz0 z), hz0 z⟩ = ⟨z.val, hz0 z⟩ := rfl
        rw [this]; exact hzV z⟩
    let sf : FU.obj V → ℂ := fun z => tf ⟨⟨z.val, hz0 z⟩, hzV z⟩
    have hsf : sf ∈ sectionRing {A : Mat | A.det = 0} (FU.obj V) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := node_localExtension U' f' hf' z.val (hz0 z) (hlift z)
      exact ⟨W, hW, hzW, g, hg, fun z' hz' => he z'.val (hz0 z') (hlift z') hz'⟩
    exact ⟨⟨sf, hsf⟩, rfl⟩

end PuncturedNodeSheaf

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

theorem quadric_zero_mem : (0 : Fin 4 → ℂ) ∈ quadraticHypersurface := by
  simp [quadraticHypersurface]

theorem quadric_line_mem {v : Fin 4 → ℂ} (hv : v ∈ quadraticHypersurface) (t : ℂ) :
    t • v ∈ quadraticHypersurface := by
  simp only [quadraticHypersurface, mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_pow] at hv ⊢
  rw [← Finset.mul_sum, hv, mul_zero]

theorem quadric_not_mem_nhds : quadraticHypersurface ∉ 𝓝 (0 : Fin 4 → ℂ) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  have hy : (![(ε/2 : ℝ), 0, 0, 0] : Fin 4 → ℂ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) (half_lt_self hε)
    fin_cases i <;> simp [abs_of_pos hε] <;> positivity
  have := hball hy
  simp [quadraticHypersurface, Fin.sum_univ_four] at this
  linarith

theorem fderiv_line (v : Fin 4 → ℂ) : fderiv ℂ (fun t : ℂ => t • v) 0 1 = v := by
  have h : HasFDerivAt (fun t : ℂ => t • v) ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℂ)).smul_const v
  rw [h.fderiv]
  simp

theorem quadric_zero_not_smooth (d : ℕ) :
    ¬ ReducedAnalytic.Smooth (evaluatedSubset quadraticHypersurface) d ⟨0, quadric_zero_mem⟩ := by
  intro hs
  obtain ⟨U, hx, Ω, e, φ, hφv, hφc, hrest⟩ := smoothTangent 4 d quadraticHypersurface _ hs
  obtain ⟨hinj, hrank, hcurve⟩ := hrest
  set p := (e.iso.hom.base ⟨⟨0, quadric_zero_mem⟩, hx⟩).val with hp
  have hpΩ : p ∈ Ω := (e.iso.hom.base ⟨⟨0, quadric_zero_mem⟩, hx⟩).property
  -- every vector of the cone is a velocity
  have hvel : ∀ v ∈ quadraticHypersurface, v ∈ LinearMap.range (fderiv ℂ φ p).toLinearMap := by
    intro v hv
    have := hcurve (fun t => t • v) ((contDiff_id.smul contDiff_const).contDiffAt) (by simp)
      (Filter.Eventually.of_forall fun t => quadric_line_mem hv t)
    rwa [fderiv_line] at this
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hv1 : (![1, Complex.I, 0, 0] : Fin 4 → ℂ) ∈ quadraticHypersurface := by
    simp [quadraticHypersurface, Fin.sum_univ_four, hI]
  have hv2 : (![1, -Complex.I, 0, 0] : Fin 4 → ℂ) ∈ quadraticHypersurface := by
    simp [quadraticHypersurface, Fin.sum_univ_four, hI]
  have hv3 : (![0, 0, 1, Complex.I] : Fin 4 → ℂ) ∈ quadraticHypersurface := by
    simp [quadraticHypersurface, Fin.sum_univ_four, hI]
  have hv4 : (![0, 0, 1, -Complex.I] : Fin 4 → ℂ) ∈ quadraticHypersurface := by
    simp [quadraticHypersurface, Fin.sum_univ_four, hI]
  have htop : LinearMap.range (fderiv ℂ φ p).toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0 / 2 + w 1 / (2 * Complex.I)) • ![1, Complex.I, 0, 0] +
        (w 0 / 2 - w 1 / (2 * Complex.I)) • ![1, -Complex.I, 0, 0] +
        (w 2 / 2 + w 3 / (2 * Complex.I)) • ![0, 0, 1, Complex.I] +
        (w 2 / 2 - w 3 / (2 * Complex.I)) • ![0, 0, 1, -Complex.I] := by
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      funext k; fin_cases k <;> simp <;> field_simp <;> ring_nf <;> simp [hI] <;> ring
    rw [hw]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hvel _ hv1)) (Submodule.smul_mem _ _ (hvel _ hv2)))
      (Submodule.smul_mem _ _ (hvel _ hv3))) (Submodule.smul_mem _ _ (hvel _ hv4))
  have hd : d = 4 := by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hrank
    exact hrank.symm
  subst hd
  -- the parametrization is a local diffeomorphism onto a neighbourhood of `0` inside the cone
  have hsurj : Surjective (fderiv ℂ φ p) := by
    intro w
    have : w ∈ LinearMap.range (fderiv ℂ φ p).toLinearMap := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu⟩
  let L : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ φ p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt φ (L : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) p := by
    have := (hφc.contDiffAt (Ω.isOpen.mem_nhds hpΩ)).hasStrictFDerivAt one_ne_zero
    exact this
  have hmap := hstrict.map_nhds_eq_of_equiv
  have himg : φ '' Ω ∈ 𝓝 (φ p) := by
    rw [← hmap]; exact Filter.image_mem_map (Ω.isOpen.mem_nhds hpΩ)
  have hφ0 : φ p = 0 := by
    have h1 := hφv (e.iso.hom.base ⟨⟨0, quadric_zero_mem⟩, hx⟩)
    exact h1.trans (congrArg (fun w => w.val.val) (e.hom_inv_base _))
  have hsub : φ '' Ω ⊆ quadraticHypersurface := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hφv ⟨y, hy⟩]
    exact (e.iso.inv.base ⟨y, hy⟩).val.property
  rw [hφ0] at himg
  exact quadric_not_mem_nhds (Filter.mem_of_superset himg hsub)

theorem nodeZeroNotSmooth (d : ℕ) : ¬ ReducedAnalytic.Smooth nodeEvaluated d ⟨0,by simp⟩ := by
  intro h
  apply quadric_zero_not_smooth d
  refine smooth_of_iso quadraticReducedIso.val (subsetModel _) (subsetModel _) ?_
  have : quadraticReducedIso.val.iso.hom.base ⟨0, quadric_zero_mem⟩ = ⟨0, by simp⟩ :=
    Subtype.ext (show quadraticSubstitution (0 : Fin 4 → ℂ) = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quadraticSubstitution])
  rw [this]
  exact h

theorem nodeSingularLocus : ReducedAnalytic.singularLocus nodeEvaluated = {⟨0,by simp⟩} := by
  ext A
  constructor
  · intro hA
    by_contra h
    have h0 : A.val ≠ 0 := fun h' => h (Subtype.ext h')
    exact hA 3 (smoothNodeAwayZero A h0)
  · rintro rfl d
    exact nodeZeroNotSmooth d

theorem reducedOrdinaryNodePointed :
    (quadraticReducedIso.val.iso.inv.base (⟨0,by simp⟩ : Node)).val = 0 := by
  show quadraticSubstitutionInv 0 = 0
  funext i; fin_cases i <;> simp [quadraticSubstitutionInv]

theorem reducedOrdinaryNodeGerm : ReducedAnalytic.PointedGermIso nodeEvaluated
    (ReducedAnalytic.evaluatedSubset quadraticHypersurface) ⟨0,by simp⟩ ⟨0,by simp [quadraticHypersurface]⟩ := by
  let e := quadraticReducedIso.val.symm
  refine ⟨(Opens.map e.iso.hom.base).obj ⊤, ⊤, trivial, trivial,
    e.restrictModels (subsetModel _) (subsetModel _) ⊤, ?_⟩
  apply Subtype.ext
  exact Subtype.ext reducedOrdinaryNodePointed

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The height `a d` of a point of the node. -/
def nodeHeight (A : Node) : ℂ := A.val 0 0 * A.val 1 1

/-- The height is holomorphic on the node. -/
def nodeHeightHol : {f : ReducedAnalytic.EvaluatedMap nodeEvaluated
    (ReducedAnalytic.evaluatedSubset (Set.univ : Set ℂ)) //
      ∀ A, (f.map.base A).val = nodeHeight A} := by
  classical
  have hmul : ContDiff ℂ ⊤ (fun A : Mat => A 0 0 * A 1 1) :=
    (contDiff_entry 0 0).mul (contDiff_entry 1 1)
  let F : nodeEvaluated.Space ⟶ (evaluatedSubset (Set.univ : Set ℂ)).Space :=
    TopCat.ofHom ⟨fun A => ⟨nodeHeight A, mem_univ _⟩,
      Continuous.subtype_mk (hmul.continuous.comp continuous_subtype_val) _⟩
  refine ⟨EvaluatedMap.ofModels (subsetModel _) (subsetModel _) F ?_ ?_, fun _ => rfl⟩
  · intro V s
    refine ⟨⟨fun y => s.val ⟨F y.val, y.property⟩, fun y => ?_⟩, rfl⟩
    obtain ⟨W, hW, hyW, g, hg, he⟩ := s.property ⟨F y.val, y.property⟩
    exact ⟨(fun A : Mat => A 0 0 * A 1 1) ⁻¹' W, hW.preimage hmul.continuous, hyW,
      g ∘ fun A : Mat => A 0 0 * A 1 1, hg.comp (hmul.of_le le_top).contDiffOn (fun _ h => h),
      fun y' hy' => he ⟨F y'.val, y'.property⟩ hy'⟩
  · intro y a ha
    exact (evaluateStalk_isUnit_iff (Set.univ : Set ℂ) y a).2 ha

theorem nodeHeight_otherProduct (A : Node) : nodeHeight A = A.val 0 1 * A.val 1 0 := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  exact sub_eq_zero.1 h

theorem northHeight (x : Fin 3 → ℂ) : nodeHeight (columnProjection (columnNorth x)) = x 0*x 1*x 2 := by
  simp [nodeHeight, columnProjection, columnNorth, columnMatrix₀]
  ring

theorem southHeight (x : Fin 3 → ℂ) : nodeHeight (columnProjection (columnSouth x)) = x 0*x 1*x 2 := by
  simp [nodeHeight, columnProjection, columnSouth, columnMatrix₁]

theorem toricHeightSquare {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι)
    (hf : HeightOneFan fan) (d : TwoConeData fan)
    (hheight : ∀ i : Fin 3, d.basis i (Fin.last 2) = 1) :
    toricHeight fan hf ∘ ambientTwoConeMap fan d =
      nodeHeight ∘ columnProjection ∘ incidenceComparison.val := by
  have hdot : ∀ i : Fin 3, dotProduct (heightCharacter 2) (d.basis i) = 1 := fun i => by
    simp [heightCharacter]
    exact hheight i
  funext z
  have hz : z ∈ range chart₀ ∪ range chart₁ := twoChartManifold.2.2.2.2.2.2.1 ▸ mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · simp only [Function.comp_apply]
    rw [(ambientTwoConeMap_spec fan d).2.2.1 x, toricHeight_chart,
      (firstCharacterChart_spec _ _ _).2 x]
    show _ = nodeHeight (columnProjection (columnNorth x))
    rw [northHeight, Fin.prod_univ_three]
    simp only [hdot, zpow_one]
  · simp only [Function.comp_apply]
    rw [(ambientTwoConeMap_spec fan d).2.2.2 y, toricHeight_chart,
      (secondCharacterChart_spec _ _ _).2 y]
    show _ = nodeHeight (columnProjection (columnSouth y))
    rw [southHeight]
    have h3 : dotProduct (heightCharacter 2) (d.basis 1 + d.basis 2 - d.basis 0) = 1 := by
      rw [dotProduct_sub, dotProduct_add, hdot, hdot, hdot]; norm_num
    simp only [hdot, h3, zpow_one]
    ring

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- Matrices whose rows lie in a line. -/
abbrev RowIncidence := {p : Node × Line // LinearMap.range (Matrix.toLin' p.1.val.transpose) ≤ p.2.submodule}

section RowTranspose

theorem continuous_transpose_mat : Continuous fun A : Mat => A.transpose :=
  continuous_id.matrix_transpose

/-- Transposition identifies the row incidence variety with the column incidence variety. -/
def rowColumnHomeo : RowIncidence ≃ₜ ColumnIncidence where
  toFun p := ⟨(⟨p.val.1.val.transpose, by rw [Matrix.det_transpose]; exact p.val.1.property⟩,
    p.val.2), p.property⟩
  invFun q := ⟨(⟨q.val.1.val.transpose, by rw [Matrix.det_transpose]; exact q.val.1.property⟩,
    q.val.2), by simpa only [Matrix.transpose_transpose] using q.property⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) rfl)
  right_inv q := Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) rfl)
  continuous_toFun := by
    have hm : Continuous fun p : RowIncidence => p.val.1.val.transpose :=
      continuous_transpose_mat.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    exact Continuous.subtype_mk ((Continuous.subtype_mk hm fun p => by
      rw [Matrix.det_transpose]; exact p.val.1.property).prodMk
      (continuous_snd.comp continuous_subtype_val)) fun p => p.property
  continuous_invFun := by
    have hm : Continuous fun q : ColumnIncidence => q.val.1.val.transpose :=
      continuous_transpose_mat.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    exact Continuous.subtype_mk ((Continuous.subtype_mk hm fun q => by
      rw [Matrix.det_transpose]; exact q.val.1.property).prodMk
      (continuous_snd.comp continuous_subtype_val)) fun q => by
        show LinearMap.range (Matrix.toLin' q.val.1.val.transpose.transpose) ≤ q.val.2.submodule
        rw [Matrix.transpose_transpose]; exact q.property

end RowTranspose

/-- The complex structure of the row incidence variety. -/
def rowAtlas : Atlas (Fin 3 → ℂ) RowIncidence :=
  ⟨by letI := columnAtlas.charts; exact ManifoldAtlasTransport.chartedSpace rowColumnHomeo.symm, by
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, Fin 3 → ℂ) 1 rowColumnHomeo.symm⟩

theorem rowColumnHomeo_bihol : Bihol rowAtlas.charts columnAtlas.charts rowColumnHomeo := by
  let _ := columnAtlas.charts
  have := columnAtlas.manifold
  let _ : ChartedSpace (Fin 3 → ℂ) RowIncidence := rowAtlas.charts
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := Fin 3 → ℂ) rowColumnHomeo.symm
  refine ⟨?_, ?_⟩
  · have h := D.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, hD, Homeomorph.symm_symm] at h
    exact h
  · have h := D.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, hD] at h
    exact h

/-- The first chart of the row incidence variety. -/
def rowNorth (x : Fin 3 → ℂ) : RowIncidence :=
  ⟨(⟨(columnMatrix₀ x).transpose,by rw [Matrix.det_transpose]; exact columnMatrix₀_det x⟩,
    Geometry.Toric.A2.projectiveSouth (x 0)),by
      simpa only [Matrix.transpose_transpose] using columnMatrix₀_range x⟩

/-- The second chart of the row incidence variety. -/
def rowSouth (x : Fin 3 → ℂ) : RowIncidence :=
  ⟨(⟨(columnMatrix₁ x).transpose,by rw [Matrix.det_transpose]; exact columnMatrix₁_det x⟩,
    Geometry.Toric.A2.projectiveNorth (x 0)),by
      simpa only [Matrix.transpose_transpose] using columnMatrix₁_range x⟩

theorem rowNorth_eq (x : Fin 3 → ℂ) : rowNorth x = rowColumnHomeo.symm (columnNorth x) := rfl

theorem rowSouth_eq (x : Fin 3 → ℂ) : rowSouth x = rowColumnHomeo.symm (columnSouth x) := rfl

theorem columnNorth_eq_homeo (x : Fin 3 → ℂ) : columnNorth x = columnHomeo (chart₀ x) := rfl

theorem columnSouth_eq_homeo (x : Fin 3 → ℂ) : columnSouth x = columnHomeo (chart₁ x) := rfl

theorem rowCharts : T2Space RowIncidence ∧ SecondCountableTopology RowIncidence ∧
    IsOpenEmbedding rowNorth ∧ IsOpenEmbedding rowSouth ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) rowAtlas.charts rowNorth ∧
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) rowAtlas.charts rowSouth ∧
    range rowNorth ∪ range rowSouth = univ ∧
    ∀ x y, rowNorth x = rowSouth y ↔ x 0 ≠ 0 ∧ y = transition x := by
  obtain ⟨hT2, hSC, hO0, hO1, hH0, hH1, hcov, hmeet⟩ := twoChartManifold
  let R : TwoChartSpace ≃ₜ RowIncidence := columnHomeo.trans rowColumnHomeo.symm
  have hR : Bihol twoChartAtlas.charts rowAtlas.charts R :=
    Bihol.trans _ _ _ columnHomeo_bihol (Bihol.symm _ _ rowColumnHomeo_bihol)
  have hN : rowNorth = R ∘ chart₀ := rfl
  have hS : rowSouth = R ∘ chart₁ := rfl
  refine ⟨R.symm.isEmbedding.t2Space, R.symm.isEmbedding.secondCountableTopology, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hN]; exact R.isOpenEmbedding.comp hO0
  · rw [hS]; exact R.isOpenEmbedding.comp hO1
  · rw [hN]; exact hol_comp _ _ _ hH0 hR.1
  · rw [hS]; exact hol_comp _ _ _ hH1 hR.1
  · rw [hN, hS, range_comp, range_comp, ← image_union, hcov, image_univ, R.range_coe]
  · intro x y
    rw [hN, hS]
    exact R.injective.eq_iff.trans (hmeet x y)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The projection of the row incidence variety to the node. -/
def rowProjection (p : RowIncidence) : Node := p.val.1

section RowHolomorphy

attribute [local instance] matSelfCharted

/-- Transposition as a continuous linear map. -/
def transposeCLM : Mat →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem rowMatrix_holomorphic :
    letI := rowAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun p : RowIncidence => p.val.1.val) := by
  let _ := rowAtlas.charts
  let _ := columnAtlas.charts
  have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 rowColumnHomeo := rowColumnHomeo_bihol.1
  have h2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun q : ColumnIncidence => q.val.1.val) :=
    contMDiff_fst.comp columnInclusion_holomorphic
  have h3 : ContMDiff 𝓘(ℂ, Mat) 𝓘(ℂ, Mat) 1 (fun A : Mat => A.transpose) :=
    (transposeCLM.contDiff.of_le le_top).contMDiff
  have := (h3.comp h2).comp h1
  convert this using 1
  funext p
  exact (Matrix.transpose_transpose _).symm

theorem rowLine_holomorphic :
    letI := rowAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun p : RowIncidence => p.val.2) := by
  let _ := rowAtlas.charts
  let _ := columnAtlas.charts
  have h1 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 rowColumnHomeo := rowColumnHomeo_bihol.1
  exact columnLine_holomorphic.comp h1

/-- The row resolution map is holomorphic. -/
def rowProjectionHol : {f : ReducedAnalytic.EvaluatedMap (ReducedAnalytic.manifoldEvaluated rowAtlas)
    nodeEvaluated // ∀ x, f.map.base x = rowProjection x} := by
  classical
  let mA := manifoldModel rowAtlas
  let mB : FunctionModel nodeEvaluated := subsetModel {A : Mat | A.det = 0}
  have hc : Continuous rowProjection := continuous_fst.comp continuous_subtype_val
  let F : (manifoldEvaluated rowAtlas).Space ⟶ nodeEvaluated.Space :=
    TopCat.ofHom ⟨rowProjection, hc⟩
  refine ⟨EvaluatedMap.ofModels mA mB F ?_ ?_, fun x => rfl⟩
  · intro V s
    letI := rowAtlas.charts
    haveI := rowAtlas.manifold
    let U : Opens RowIncidence := (Opens.map F).obj V
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1
        (fun y : U => s.val ⟨F y.val, y.property⟩) := by
      intro y
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨F y.val, y.property⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H y'.val.val.1.val) y :=
        ((hH.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((rowMatrix_holomorphic y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | y'.val.val.1.val ∈ W} :=
        hW.preimage (rowMatrix_holomorphic.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨F y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨F y.val, y.property⟩, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro y a ha
    exact (evaluateStalk_isUnit_iff {A : Mat | A.det = 0} y a).2 ha

end RowHolomorphy

/-- The row incidence variety is the total space of `O(-1) ⊕ O(-1)` by its two rows. -/
def rowTotalSpaceComparison : {e : RowIncidence ≃ₜ TautologicalSum //
    Bihol rowAtlas.charts tautologicalSumAtlas.charts e ∧
    (∀ p, (e p).val = (p.val.2,p.val.1.val 0,p.val.1.val 1)) ∧
    ∀ p, (e.symm p).val.1.val = Matrix.of ![p.val.2.1,p.val.2.2]} := by
  let R : TwoChartSpace ≃ₜ RowIncidence := columnHomeo.trans rowColumnHomeo.symm
  have hR : Bihol twoChartAtlas.charts rowAtlas.charts R :=
    Bihol.trans _ _ _ columnHomeo_bihol (Bihol.symm _ _ rowColumnHomeo_bihol)
  let e : RowIncidence ≃ₜ TautologicalSum := R.symm.trans twoChartTotalSpace
  have he : Bihol rowAtlas.charts tautologicalSumAtlas.charts e :=
    Bihol.trans _ _ _ (Bihol.symm _ _ hR) twoChartTotalSpace_spec.1
  have hval : ∀ p, (e p).val = (p.val.2,p.val.1.val 0,p.val.1.val 1) := by
    intro p
    obtain ⟨z, rfl⟩ := R.surjective p
    have hz : z ∈ range chart₀ ∪ range chart₁ := twoChartManifold.2.2.2.2.2.2.1 ▸ mem_univ z
    show (twoChartTotalSpace (R.symm (R z))).val = _
    rw [R.symm_apply_apply]
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [show twoChartTotalSpace (chart₀ x) = sumNorth x from
        congrFun twoChartTotalSpace_spec.2.1 x]
      change (sumNorth x).val = ((rowNorth x).val.2, (rowNorth x).val.1.val 0,
        (rowNorth x).val.1.val 1)
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext k <;> fin_cases k <;>
        simp [sumNorth, rowNorth, columnMatrix₀, mul_comm]
    · rw [show twoChartTotalSpace (chart₁ y) = sumSouth y from
        congrFun twoChartTotalSpace_spec.2.2 y]
      change (sumSouth y).val = ((rowSouth y).val.2, (rowSouth y).val.1.val 0,
        (rowSouth y).val.1.val 1)
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext k <;> fin_cases k <;>
        simp [sumSouth, rowSouth, columnMatrix₁, mul_comm]
  refine ⟨e, he, hval, fun p => ?_⟩
  have h := hval (e.symm p)
  rw [e.apply_symm_apply] at h
  ext i j
  fin_cases i
  · exact (congrFun (congrArg (fun q => q.2.1) h) j).symm
  · exact (congrFun (congrArg (fun q => q.2.2) h) j).symm

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The point of the zero fibre of the row resolution over a line. -/
def rowZero (l : Line) : RowIncidence := ⟨(⟨0,by simp⟩,l),by simp⟩

theorem rowProjection_eq_zero_iff (p : RowIncidence) :
    rowProjection p = ⟨0,by simp⟩ ↔ p = rowZero p.val.2 := by
  constructor
  · intro h
    exact Subtype.ext (Prod.ext h rfl)
  · intro h
    rw [h]; rfl

/-- The zero fibre of the row resolution is the projective line. -/
def rowZeroFibreHomeomorph : {e : Line ≃ₜ {p : RowIncidence // rowProjection p = ⟨0,by simp⟩} //
    (∀ l, (e l).val = rowZero l) ∧ ∀ p, e.symm p = p.val.val.2} :=
  ⟨{ toFun := fun l => ⟨rowZero l, rfl⟩
     invFun := fun p => p.val.val.2
     left_inv := fun _ => rfl
     right_inv := fun p => Subtype.ext ((rowProjection_eq_zero_iff p.val).1 p.property).symm
     continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
       (continuous_const.prodMk continuous_id) _) _
     continuous_invFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) },
   fun _ => rfl, fun _ => rfl⟩

theorem rowZero_eq (l : Line) : rowZero l = rowColumnHomeo.symm (columnZero l) :=
  Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_zero).symm) rfl)

theorem rowZero_holomorphic : Hol (inferInstance : ChartedSpace ℂ Line) rowAtlas.charts rowZero := by
  have h : rowZero = rowColumnHomeo.symm ∘ columnZero := funext rowZero_eq
  rw [h]
  exact hol_comp _ _ _ columnZero_holomorphic.1 rowColumnHomeo_bihol.2

section RowZeroFibre

/-- The zero fibre of the row resolution with its reduced structure is the projective line. -/
def rowZeroReducedIso : {e : ReducedAnalytic.EvaluatedIso
    (ReducedAnalytic.manifoldEvaluated (⟨inferInstance,lineIsManifoldOne⟩ : Atlas ℂ Line))
    (ReducedAnalytic.manifoldSubset rowAtlas {p | rowProjection p = ⟨0,by simp⟩}) //
      (∀ l, (e.iso.hom.base l).val = rowZero l) ∧ ∀ p, e.iso.inv.base p = p.val.val.2} := by
  classical
  let Z0 : Set RowIncidence := {p | rowProjection p = ⟨0,by simp⟩}
  let la : Atlas ℂ Line := ⟨inferInstance,lineIsManifoldOne⟩
  let mA := manifoldModel la
  let mB := manifoldSubsetModel rowAtlas Z0
  let h := rowZeroFibreHomeomorph.val
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl, fun _ => rfl⟩
  · intro V s
    let U : Opens Line := (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated la).Space)
      (Y := (manifoldSubset rowAtlas Z0).Space) h).hom).obj V
    have hsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun y : U => s.val ⟨h y.val, y.property⟩) := by
      intro y
      letI := rowAtlas.charts
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨h y.val, y.property⟩
      have hH' : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H W := hH
      have hz : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 rowZero := rowZero_holomorphic
      have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H (rowZero y'.val)) y :=
        (hH'.contMDiffAt (hW.mem_nhds hyW)).comp y ((hz y.val).comp y (contMDiff_subtype_val y))
      refine hc.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | rowZero y'.val ∈ W} :=
        hW.preimage (hz.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨h y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨h y.val, y.property⟩, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro V t
    letI := rowAtlas.charts
    haveI := rowAtlas.manifold
    let U : Opens Line := (Opens.map (TopCat.isoOfHomeo (X := (manifoldEvaluated la).Space)
      (Y := (manifoldSubset rowAtlas Z0).Space) h).hom).obj V
    let tf : U → ℂ := mA.val _ t
    have ht : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      have h' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ tf := t.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hmem : ∀ z : V, z.val.val.val.2 ∈ U := fun z => by
      show h z.val.val.val.2 ∈ V
      have : h z.val.val.val.2 = z.val := rowZeroFibreHomeomorph.val.apply_symm_apply z.val
      exact this ▸ z.property
    let sf : V → ℂ := fun z => tf ⟨z.val.val.val.2, hmem z⟩
    let W : Opens RowIncidence := ⟨{q | q.val.2 ∈ U},
      U.isOpen.preimage (continuous_snd.comp continuous_subtype_val)⟩
    let H : RowIncidence → ℂ := fun q => if hq : q.val.2 ∈ U then tf ⟨q.val.2, hq⟩ else 0
    have hHW : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H W := by
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => (⟨q.val.val.2, q.property⟩ : U)) :=
        (ComplexManifold.holomorphic_into_open_iff U _).2
          (rowLine_holomorphic.comp contMDiff_subtype_val)
      have hres : (fun q : W => H q.val) = tf ∘ fun q : W => (⟨q.val.val.2, q.property⟩ : U) :=
        funext fun q => dif_pos q.property
      have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => H q.val) := by
        rw [hres]; exact ht.comp hρ
      intro q hq
      have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun q : W => H q.val) ⟨q, hq⟩ := hc _
      rw [contMDiffAt_subtype_iff] at h1
      exact h1.contMDiffWithinAt
    have hsf : sf ∈ manifoldSectionRing rowAtlas Z0 V := fun z =>
      ⟨W, W.isOpen, hmem z, H, hHW, fun z' hz' => dif_pos hz'⟩
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    rfl

end RowZeroFibre

theorem rowIncidence_closed :
    IsClosed {p : Node × Line | LinearMap.range (Matrix.toLin' p.1.val.transpose) ≤ p.2.submodule} := by
  have hT : Continuous fun p : Node × Line =>
      ((⟨p.1.val.transpose, by rw [Matrix.det_transpose]; exact p.1.property⟩ : Node), p.2) :=
    (Continuous.subtype_mk (continuous_transpose_mat.comp (continuous_subtype_val.comp continuous_fst))
      _).prodMk continuous_snd
  exact columnIncidence_closed.preimage hT

theorem rowProjection_properSurjective : IsProperMap rowProjection ∧ Surjective rowProjection := by
  refine ⟨?_, fun A => ?_⟩
  · have h1 : IsProperMap (Subtype.val : RowIncidence → Node × Line) :=
      rowIncidence_closed.isProperMap_subtypeVal
    exact isProperMap_fst_of_compactSpace.comp h1
  · obtain ⟨q, hq⟩ := columnProjection_surjective
      ⟨A.val.transpose, by rw [Matrix.det_transpose]; exact A.property⟩
    refine ⟨rowColumnHomeo.symm q, Subtype.ext ?_⟩
    show q.val.1.val.transpose = A.val
    have := congrArg Subtype.val hq
    rw [show q.val.1.val = A.val.transpose from this, Matrix.transpose_transpose]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The transpose of a point of the node. -/
def nodeTranspose (A : Node) : Node := ⟨A.val.transpose, by rw [Matrix.det_transpose]; exact A.property⟩

theorem nodeTranspose_ne_zero {A : Node} (h : A.val ≠ 0) : (nodeTranspose A).val ≠ 0 := by
  intro h'
  apply h
  have h2 := congrArg Matrix.transpose h'
  rw [Matrix.transpose_zero] at h2
  rw [← Matrix.transpose_transpose A.val]
  exact h2

/-- The points of the row incidence variety off the zero fibre. -/
def rowPuncture : TopologicalSpace.Opens RowIncidence :=
  ⟨{p | p.val.1.val ≠ 0}, isOpen_ne.preimage
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))⟩

/-- The point of the row incidence variety over a nonzero matrix of the node. -/
def rowLiftOf (A : Node) (hA : A.val ≠ 0) : RowIncidence :=
  ⟨(A, lineOfMat A.val.transpose), lineOfMat_spec (nodeTranspose A).property (nodeTranspose_ne_zero hA)⟩

theorem rowLiftOf_eq (A : Node) (hA : A.val ≠ 0) :
    rowLiftOf A hA = rowColumnHomeo.symm (columnLiftOf (nodeTranspose A) (nodeTranspose_ne_zero hA)) :=
  Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_transpose _).symm) rfl)

/-- Off the zero fibre the row resolution is a homeomorphism. -/
def puncturedRowInverse : {e : nodePuncture ≃ₜ rowPuncture //
    (∀ A, rowProjection (e A).val = A.val) ∧ ∀ p, e.symm p = ⟨rowProjection p.val,p.property⟩} :=
  ⟨{ toFun := fun A => ⟨rowLiftOf A.val A.property, A.property⟩
     invFun := fun p => ⟨rowProjection p.val, p.property⟩
     left_inv := fun _ => rfl
     right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
       (lineOfMat_unique (nodeTranspose p.val.val.1).property
         (nodeTranspose_ne_zero p.property) p.val.property)))
     continuous_toFun := by
       have hT : Continuous fun A : nodePuncture =>
           (⟨nodeTranspose A.val, nodeTranspose_ne_zero A.property⟩ : nodePuncture) :=
         Continuous.subtype_mk (Continuous.subtype_mk (continuous_transpose_mat.comp
           (continuous_subtype_val.comp continuous_subtype_val)) _) _
       exact Continuous.subtype_mk (Continuous.subtype_mk
         (continuous_subtype_val.prodMk (continuous_lineOfMat_puncture.comp hT)) _) _
     continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).comp
       continuous_subtype_val) _ },
   fun _ => rfl, fun _ => rfl⟩

section PuncturedRowIso

attribute [local instance] matSelfCharted

/-- **Off the zero fibre the row resolution is an isomorphism of reduced spaces.** -/
def puncturedRowIso : {e : ReducedAnalytic.EvaluatedIso (nodeEvaluated.restrict nodePuncture)
    ((ReducedAnalytic.manifoldEvaluated rowAtlas).restrict rowPuncture) //
      ∀ A, e.iso.hom.base A = puncturedRowInverse.val A} := by
  classical
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    nodePuncture
  let mB := restrictModel (manifoldModel rowAtlas) rowPuncture
  let h := puncturedRowInverse.val
  let T := rowColumnHomeo
  let FUc : Opens ((manifoldEvaluated rowAtlas).restrict rowPuncture).Space ⥤
      Opens (manifoldEvaluated rowAtlas).Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (rowPuncture.isOpen.isOpenEmbedding_subtypeVal
        (X := (manifoldEvaluated rowAtlas).Space)).isOpenMap
  let FUn : Opens (nodeEvaluated.restrict nodePuncture).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      (nodePuncture.isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl⟩
  · intro V s
    letI := rowAtlas.charts
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict nodePuncture).Space)
      (Y := ((manifoldEvaluated rowAtlas).restrict rowPuncture).Space) h).hom).obj V
    let Ur : Opens RowIncidence := FUc.obj V
    let f : Ur → ℂ := (manifoldModel rowAtlas).val Ur s
    have hf : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ f := s.2
      exact h'.of_le (by exact_mod_cast le_top)
    let Uc : Opens ColumnIncidence := ⟨T.symm ⁻¹' Ur, Ur.isOpen.preimage T.symm.continuous⟩
    let fc : Uc → ℂ := fun q => f ⟨T.symm q.val, q.property⟩
    have hfc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 fc := by
      have := rowAtlas.manifold
      have hTs : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 T.symm := rowColumnHomeo_bihol.2
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
          (fun q : Uc => (⟨T.symm q.val, q.property⟩ : Ur)) :=
        (ComplexManifold.holomorphic_into_open_iff Ur _).2 (hTs.comp contMDiff_subtype_val)
      exact hf.comp hρ
    have hz0 : ∀ z : FUn.obj P, z.val.val ≠ 0 := fun z => by
      obtain ⟨a, _, ha⟩ := z.property
      rw [← ha]; exact a.property
    have hzU : ∀ z : FUn.obj P, rowLiftOf z.val (hz0 z) ∈ Ur := fun z => by
      obtain ⟨a, haP, ha⟩ := z.property
      have : a = ⟨z.val, hz0 z⟩ := Subtype.ext ha
      subst this
      exact ⟨h ⟨z.val, hz0 z⟩, haP, rfl⟩
    have hzc : ∀ z : FUn.obj P, columnLiftOf (nodeTranspose z.val)
        (nodeTranspose_ne_zero (hz0 z)) ∈ Uc := fun z => by
      have e1 := rowLiftOf_eq z.val (hz0 z)
      show T.symm _ ∈ Ur
      exact e1 ▸ hzU z
    let tf : FUn.obj P → ℂ := fun z => f ⟨rowLiftOf z.val (hz0 z), hzU z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FUn.obj P) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := node_localExtension Uc fc hfc (nodeTranspose z.val)
        (nodeTranspose_ne_zero (hz0 z)) (hzc z)
      refine ⟨transposeCLM ⁻¹' W, hW.preimage transposeCLM.continuous, hzW, g ∘ transposeCLM,
        hg.comp (transposeCLM.contDiff.of_le le_top).contDiffOn (fun _ h => h), fun z' hz' => ?_⟩
      have := he (nodeTranspose z'.val) (nodeTranspose_ne_zero (hz0 z')) (hzc z') hz'
      refine this.trans (congrArg f (Subtype.ext ?_))
      exact (rowLiftOf_eq z'.val (hz0 z')).symm
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    letI := rowAtlas.charts
    haveI := rowAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict nodePuncture).Space)
      (Y := ((manifoldEvaluated rowAtlas).restrict rowPuncture).Space) h).hom).obj V
    let Ur : Opens RowIncidence := FUc.obj V
    have hqP : ∀ q : Ur, rowProjection q.val ∈ FUn.obj P := fun q => by
      obtain ⟨a, haV, ha⟩ := q.property
      refine ⟨h.symm a, ?_, ?_⟩
      · show h (h.symm a) ∈ V
        have := h.apply_symm_apply a
        exact this ▸ haV
      · show rowProjection a.val = rowProjection q.val
        rw [← ha]; rfl
    let sf : Ur → ℂ := fun q => t.val ⟨rowProjection q.val, hqP q⟩
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 sf := by
      intro y
      obtain ⟨W, hW, hyW, g, hg, he⟩ := t.property ⟨rowProjection y.val, hqP y⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : Ur => g y'.val.val.1.val) y :=
        ((hg.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((rowMatrix_holomorphic y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : Ur | y'.val.val.1.val ∈ W} :=
        hW.preimage (rowMatrix_holomorphic.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨rowProjection y'.val, hqP y'⟩ hy').symm
    exact ⟨by exact ⟨sf, contMDiff_infty_of_one hsm⟩, rfl⟩

end PuncturedRowIso

theorem rowZero_mfderiv_injective :
    letI := rowAtlas.charts
    ∀ l : Line, Injective (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) rowZero l) := by
  intro l
  let _ := columnAtlas.charts
  have _ := columnAtlas.manifold
  let _ := rowAtlas.charts
  have _ := rowAtlas.manifold
  have hrz : rowZero = rowColumnHomeo.symm ∘ columnZero := funext rowZero_eq
  have hz : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 columnZero := columnZero_holomorphic.1
  have h1 : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) columnZero l :=
    (hz l).mdifferentiableAt one_ne_zero
  have hh : ContMDiff 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 rowColumnHomeo.symm := rowColumnHomeo_bihol.2
  have h2 : MDifferentiableAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) rowColumnHomeo.symm (columnZero l) :=
    (hh _).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp l h2 h1
  have hb := bijective_mfderiv_of_injective rfl rowColumnHomeo.symm hh rowColumnHomeo.symm.injective
    (columnZero l)
  intro u v huv
  rw [hrz] at huv
  apply columnZero_mfderiv_injective l
  apply hb.1
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc]
  exact huv

theorem rowComplexSmallness :
    letI := rowAtlas.charts
    ∀ l : Line, Module.finrank ℂ ((Fin 3 → ℂ) ⧸
      LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) rowZero l).toLinearMap) = 2 := by
  intro l
  let _ := rowAtlas.charts
  have hinj := rowZero_mfderiv_injective l
  let D : ℂ →L[ℂ] (Fin 3 → ℂ) := by exact mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,Fin 3 → ℂ) rowZero l
  show Module.finrank ℂ ((Fin 3 → ℂ) ⧸ LinearMap.range D.toLinearMap) = 2
  have hinj' : Injective D := hinj
  have hr := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj'
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range D.toLinearMap)
  rw [hr, Module.finrank_self, Module.finrank_fin_fun] at hq
  omega

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- Projective three-space. -/
abbrev ProjectiveThree := Geometry.Toric.A2.CP 3

section ProjectiveThreeCharts

theorem insertNth_one_ne_zero (i : Fin 4) (x : Fin 3 → ℂ) : (Fin.insertNth i 1 x : Fin 4 → ℂ) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)

/-- The affine chart `x ↦ [x with 1 inserted at i]`. -/
def projectiveThreeChart (i : Fin 4) (x : Fin 3 → ℂ) : ProjectiveThree :=
  Projectivization.mk ℂ (Fin.insertNth i 1 x) (insertNth_one_ne_zero i x)

/-- The affine coordinates of a point in the chart domain `rep i ≠ 0`. -/
def projectiveThreeCoord (i : Fin 4) (p : ProjectiveThree) : Fin 3 → ℂ :=
  fun j => p.rep (i.succAbove j) / p.rep i

theorem rep_ratio_mk {v : Fin 4 → ℂ} (hv : v ≠ 0) (a b : Fin 4) (hb : v b ≠ 0) :
    (Projectivization.mk ℂ v hv).rep a / (Projectivization.mk ℂ v hv).rep b = v a / v b := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem projectiveThreeCoord_chart (i : Fin 4) (x : Fin 3 → ℂ) :
    projectiveThreeCoord i (projectiveThreeChart i x) = x := by
  funext j
  rw [projectiveThreeCoord, projectiveThreeChart, rep_ratio_mk _ _ _ (by simp)]
  simp

theorem projectiveThreeChart_rep_ne (i : Fin 4) (x : Fin 3 → ℂ) :
    (projectiveThreeChart i x).rep i ≠ 0 := by
  rw [projectiveThreeChart, Ne, rep_projMk_eq_zero_iff]; simp

theorem projectiveThreeChart_coord (i : Fin 4) (p : ProjectiveThree) (hp : p.rep i ≠ 0) :
    projectiveThreeChart i (projectiveThreeCoord i p) = p := by
  conv_rhs => rw [← projMk_rep p]
  rw [projectiveThreeChart, Projectivization.mk_eq_mk_iff']
  refine ⟨(p.rep i)⁻¹, ?_⟩
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [hp]
  · simp [projectiveThreeCoord, div_eq_inv_mul]

theorem isOpen_rep_ne (i : Fin 4) : IsOpen {p : ProjectiveThree | p.rep i ≠ 0} := by
  rw [isOpen_CP_iff]
  have : (Projectivization.mk' ℂ ⁻¹' {p : ProjectiveThree | p.rep i ≠ 0} :
      Set {v : Fin 4 → ℂ // v ≠ 0}) = {v | v.val i ≠ 0} := by
    ext v
    simp only [mem_preimage, mem_setOf_eq, Projectivization.mk'_eq_mk, Ne, rep_projMk_eq_zero_iff]
  rw [this]
  exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)

theorem continuousOn_projectiveThreeCoord (i : Fin 4) :
    ContinuousOn (projectiveThreeCoord i) {p | p.rep i ≠ 0} := by
  rw [isOpenQuotientMap_projMk'.isQuotientMap.continuousOn_isOpen_iff (isOpen_rep_ne i)]
  have hev : ∀ v ∈ (Projectivization.mk' ℂ ⁻¹' {p : ProjectiveThree | p.rep i ≠ 0} :
      Set {v : Fin 4 → ℂ // v ≠ 0}),
      (projectiveThreeCoord i ∘ Projectivization.mk' ℂ) v = fun j => v.val (i.succAbove j) / v.val i := by
    intro v hv
    have hvi : v.val i ≠ 0 := by
      have := hv; simp only [mem_preimage, mem_setOf_eq, Projectivization.mk'_eq_mk, Ne,
        rep_projMk_eq_zero_iff] at this; exact this
    funext j
    simp only [comp_apply, projectiveThreeCoord, Projectivization.mk'_eq_mk]
    exact rep_ratio_mk v.property _ _ hvi
  refine ContinuousOn.congr ?_ hev
  refine continuousOn_pi.2 fun j => ?_
  refine ContinuousOn.div ((continuous_apply _).comp continuous_subtype_val).continuousOn
    ((continuous_apply _).comp continuous_subtype_val).continuousOn fun v hv => ?_
  simpa [Projectivization.mk'_eq_mk, rep_projMk_eq_zero_iff] using hv

theorem continuous_projectiveThreeChart (i : Fin 4) : Continuous (projectiveThreeChart i) :=
  continuous_projMk (continuous_pi fun k => by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply j) _

/-- The affine charts of projective three-space. -/
def projectiveThreeChartFamily (i : Fin 4) : OpenPartialHomeomorph ProjectiveThree (Fin 3 → ℂ) :=
  parametrizationChart (projectiveThreeChart i) (projectiveThreeCoord i) {p | p.rep i ≠ 0}
    (isOpen_rep_ne i) (projectiveThreeChart_rep_ne i) (projectiveThreeCoord_chart i)
    (projectiveThreeChart_coord i) (continuous_projectiveThreeChart i)
    (continuousOn_projectiveThreeCoord i)

theorem projectiveThree_covered (p : ProjectiveThree) :
    ∃ i, p ∈ (projectiveThreeChartFamily i).source := by
  by_contra h; push_neg at h
  apply p.rep_nonzero
  funext k
  by_contra hk
  exact h k hk

theorem projectiveThree_transitions (i k : Fin 4) :
    ContDiffOn ℂ 1 ((projectiveThreeChartFamily i).symm.trans (projectiveThreeChartFamily k))
      ((projectiveThreeChartFamily i).symm.trans (projectiveThreeChartFamily k)).source := by
  let v : (Fin 3 → ℂ) → (Fin 4 → ℂ) := fun x => Fin.insertNth i 1 x
  have hv : ContDiff ℂ ⊤ v := by
    refine contDiff_pi.2 fun m => ?_
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨j, rfl⟩
    · simp only [v, Fin.insertNth_apply_same]; exact contDiff_const
    · simp only [v, Fin.insertNth_apply_succAbove]; exact contDiff_apply ℂ ℂ j
  have hsrc : ((projectiveThreeChartFamily i).symm.trans (projectiveThreeChartFamily k)).source =
      {x | v x k ≠ 0} := by
    ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage, mem_setOf_eq]
    show x ∈ univ ∧ (projectiveThreeChart i x).rep k ≠ 0 ↔ _
    rw [projectiveThreeChart, Ne, rep_projMk_eq_zero_iff]
    simp [v]
  rw [hsrc]
  have hvm : ∀ m, ContDiff ℂ ⊤ (fun x => v x m) := fun m => contDiff_pi.1 hv m
  refine (contDiffOn_pi.2 fun j => (((hvm (k.succAbove j)).contDiffOn.div (hvm k).contDiffOn
    fun x hx => hx).of_le le_top)).congr fun x hx => ?_
  funext j
  show projectiveThreeCoord k (projectiveThreeChart i x) j = _
  exact rep_ratio_mk _ _ _ hx

end ProjectiveThreeCharts

/-- The complex structure of projective three-space. -/
def projectiveThreeAtlas : Atlas (Fin 3 → ℂ) ProjectiveThree :=
  ⟨ComplexManifold.coverAtlas projectiveThreeChartFamily projectiveThree_covered,
    ComplexManifold.coverAtlas_isManifold _ _ projectiveThree_transitions⟩

theorem projectiveThreeAtlas_spec :
    (∀ i : Fin 4, IsOpenEmbedding (projectiveThreeChart i) ∧
      Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) projectiveThreeAtlas.charts (projectiveThreeChart i) ∧
      range (projectiveThreeChart i) = {p | p.rep i ≠ 0} ∧
      ∀ x j, (projectiveThreeChart i x).rep (i.succAbove j) / (projectiveThreeChart i x).rep i = x j) ∧
    (⋃ i : Fin 4, range (projectiveThreeChart i)) = univ := by
  have hrange : ∀ i, range (projectiveThreeChart i) = {p | p.rep i ≠ 0} := fun i => by
    ext p
    constructor
    · rintro ⟨x, rfl⟩; exact projectiveThreeChart_rep_ne i x
    · intro hp; exact ⟨_, projectiveThreeChart_coord i p hp⟩
  refine ⟨fun i => ⟨?_, ?_, hrange i, fun x j => congrFun (projectiveThreeCoord_chart i x) j⟩, ?_⟩
  · have : (projectiveThreeChartFamily i).symm.source = univ := rfl
    exact (projectiveThreeChartFamily i).symm.to_isOpenEmbedding this
  · let _ := projectiveThreeAtlas.charts
    have h := (coverAtlas_chart_holomorphic projectiveThreeChartFamily projectiveThree_covered
      projectiveThree_transitions i).2
    have ht : (projectiveThreeChartFamily i).target = univ := rfl
    rw [ht, contMDiffOn_univ] at h
    exact h
  · rw [eq_univ_iff_forall]
    intro p
    obtain ⟨i, hi⟩ := projectiveThree_covered p
    exact mem_iUnion.2 ⟨i, (hrange i).symm ▸ hi⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The quadric `p₀ p₃ = p₁ p₂` in projective three-space. -/
def projectiveQuadricSet : Set ProjectiveThree := {p | p.rep 0*p.rep 3-p.rep 1*p.rep 2=0}

/-- The quadric as a space. -/
abbrev ProjectiveQuadric := projectiveQuadricSet

/-- The quadric with its reduced structure. -/
def projectiveQuadricEvaluated : ReducedAnalytic.EvaluatedSpace :=
  ReducedAnalytic.manifoldSubset projectiveThreeAtlas projectiveQuadricSet

/-- The product complex structure on `ℙ¹ × ℙ¹`. -/
def lineProductAtlas : Atlas (ℂ × ℂ) (Line × Line) := ⟨prodChartedSpace ℂ Line ℂ Line, by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) Line Line⟩

section Segre

theorem mk_mem_quadric_iff {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ projectiveQuadricSet ↔ v 0 * v 3 - v 1 * v 2 = 0 := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  show (Projectivization.mk ℂ v hv).rep 0 * _ - _ = 0 ↔ _
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · intro e
    have : c ^ 2 * (v 0 * v 3 - v 1 * v 2) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hc)
  · intro e; linear_combination c ^ 2 * e

/-- The outer product `l ⊗ m` in the coordinates `(l₀m₀, l₀m₁, l₁m₀, l₁m₁)`. -/
def outerVec (l m : Fin 2 → ℂ) : Fin 4 → ℂ := ![l 0 * m 0, l 0 * m 1, l 1 * m 0, l 1 * m 1]

theorem outerVec_ne_zero {l m : Fin 2 → ℂ} (hl : l ≠ 0) (hm : m ≠ 0) : outerVec l m ≠ 0 := by
  intro h
  have hl' : l 0 ≠ 0 ∨ l 1 ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hl (funext fun i => by fin_cases i; exacts [hc.1, hc.2])
  have hm' : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hm (funext fun i => by fin_cases i; exacts [hc.1, hc.2])
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [outerVec] at h0 h1 h2 h3
  rcases hl' with hl0 | hl1 <;> rcases hm' with hm0 | hm1 <;> simp_all

theorem outerVec_quadric (l m : Fin 2 → ℂ) :
    outerVec l m 0 * outerVec l m 3 - outerVec l m 1 * outerVec l m 2 = 0 := by
  simp [outerVec]; ring

/-- The point of the quadric of a nonzero matrix of the node. -/
def projectiveMatrix (A : Node) (h : A.val ≠ 0) : ProjectiveQuadric :=
  ⟨Projectivization.mk ℂ ![A.val 0 0,A.val 0 1,A.val 1 0,A.val 1 1] (by
    intro h0; apply h; ext i j
    fin_cases i <;> fin_cases j
    exacts [congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3]),
    (mk_mem_quadric_iff _).2 (by
      have := A.property
      rw [Matrix.det_fin_two] at this
      simpa using this)⟩

/-- The Segre embedding `ℙ¹ × ℙ¹ → ℙ³`. -/
def segre (p : Line × Line) : ProjectiveQuadric :=
  ⟨Projectivization.mk ℂ ![p.1.rep 0*p.2.rep 0,p.1.rep 0*p.2.rep 1,
    p.1.rep 1*p.2.rep 0,p.1.rep 1*p.2.rep 1] (outerVec_ne_zero p.1.rep_nonzero p.2.rep_nonzero),
    (mk_mem_quadric_iff _).2 (outerVec_quadric p.1.rep p.2.rep)⟩

theorem segre_mk {l m : Fin 2 → ℂ} (hl : l ≠ 0) (hm : m ≠ 0) :
    (segre (Projectivization.mk ℂ l hl, Projectivization.mk ℂ m hm)).val =
      Projectivization.mk ℂ (outerVec l m) (outerVec_ne_zero hl hm) := by
  obtain ⟨c, hc, h⟩ := rep_projMk hl
  obtain ⟨d, hd, h'⟩ := rep_projMk hm
  show Projectivization.mk ℂ (outerVec _ _) _ = _
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨c * d, ?_⟩
  rw [h, h']
  funext k; fin_cases k <;> simp [outerVec] <;> ring

end Segre

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section SegreInverse

/-- The index of the entry `(i, k)` among the four homogeneous coordinates. -/
def entryIndex (i k : Fin 2) : Fin 4 := ⟨2 * i.val + k.val, by omega⟩

/-- The `k`-th column of the matrix `[[v₀, v₁], [v₂, v₃]]`. -/
def colOf (v : Fin 4 → ℂ) (k : Fin 2) : Fin 2 → ℂ := ![v (entryIndex 0 k), v (entryIndex 1 k)]

/-- The `i`-th row of the matrix `[[v₀, v₁], [v₂, v₃]]`. -/
def rowOf (v : Fin 4 → ℂ) (i : Fin 2) : Fin 2 → ℂ := ![v (entryIndex i 0), v (entryIndex i 1)]

theorem colOf_ne_zero {v : Fin 4 → ℂ} {i k : Fin 2} (h : v (entryIndex i k) ≠ 0) : colOf v k ≠ 0 := by
  intro h0; apply h
  fin_cases i
  · exact congrFun h0 0
  · exact congrFun h0 1

theorem rowOf_ne_zero {v : Fin 4 → ℂ} {i k : Fin 2} (h : v (entryIndex i k) ≠ 0) : rowOf v i ≠ 0 := by
  intro h0; apply h
  fin_cases k
  · exact congrFun h0 0
  · exact congrFun h0 1

theorem colOf_outerVec (l m : Fin 2 → ℂ) (k : Fin 2) : colOf (outerVec l m) k = m k • l := by
  funext a; fin_cases k <;> fin_cases a <;> simp [colOf, outerVec, entryIndex, mul_comm]

theorem rowOf_outerVec (l m : Fin 2 → ℂ) (i : Fin 2) : rowOf (outerVec l m) i = l i • m := by
  funext a; fin_cases i <;> fin_cases a <;> simp [rowOf, outerVec, entryIndex]

theorem colOf_smul (c : ℂ) (v : Fin 4 → ℂ) (k : Fin 2) : colOf (c • v) k = c • colOf v k := by
  funext a; fin_cases a <;> simp [colOf]

theorem rowOf_smul (c : ℂ) (v : Fin 4 → ℂ) (i : Fin 2) : rowOf (c • v) i = c • rowOf v i := by
  funext a; fin_cases a <;> simp [rowOf]

theorem projMk_smul {w : Fin 2 → ℂ} (hw : w ≠ 0) {c : ℂ} (hc : c ≠ 0) (h : c • w ≠ 0) :
    Projectivization.mk ℂ (c • w) h = Projectivization.mk ℂ w hw :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ h hw).2 ⟨c, rfl⟩

theorem projMk_rep_line (l : Line) {c : ℂ} (h : c • l.rep ≠ 0) :
    Projectivization.mk ℂ (c • l.rep) h = l := by
  have hc : c ≠ 0 := fun hc => h (by rw [hc, zero_smul])
  rw [projMk_smul l.rep_nonzero hc h, projMk_rep]

theorem segre_rep (p : Line × Line) : ∃ c : ℂ, c ≠ 0 ∧
    (segre p).val.rep = c • outerVec p.1.rep p.2.rep := by
  obtain ⟨c, hc, h⟩ := rep_projMk (outerVec_ne_zero p.1.rep_nonzero p.2.rep_nonzero)
  exact ⟨c, hc, h⟩

/-- The retraction near points with a nonzero entry `(i, k)`: the line of the `k`-th column and
the line of the `i`-th row. -/
def segreRetraction (i k : Fin 2) (p : ProjectiveThree) (hp : p.rep (entryIndex i k) ≠ 0) :
    Line × Line :=
  (Projectivization.mk ℂ (colOf p.rep k) (colOf_ne_zero hp),
    Projectivization.mk ℂ (rowOf p.rep i) (rowOf_ne_zero hp))

theorem segreRetraction_segre (i k : Fin 2) (q : Line × Line)
    (hp : (segre q).val.rep (entryIndex i k) ≠ 0) :
    segreRetraction i k (segre q).val hp = q := by
  obtain ⟨c, hc, h⟩ := segre_rep q
  have hcol : colOf (segre q).val.rep k = (c * q.2.rep k) • q.1.rep := by
    rw [h, colOf_smul, colOf_outerVec, smul_smul]
  have hrow : rowOf (segre q).val.rep i = (c * q.1.rep i) • q.2.rep := by
    rw [h, rowOf_smul, rowOf_outerVec, smul_smul]
  refine Prod.ext ?_ ?_
  · show Projectivization.mk ℂ (colOf (segre q).val.rep k) _ = q.1
    simp only [hcol]
    exact projMk_rep_line q.1 _
  · show Projectivization.mk ℂ (rowOf (segre q).val.rep i) _ = q.2
    simp only [hrow]
    exact projMk_rep_line q.2 _

theorem exists_entry_ne_zero (v : Fin 4 → ℂ) (hv : v ≠ 0) : ∃ i k : Fin 2, v (entryIndex i k) ≠ 0 := by
  by_contra h; push_neg at h
  apply hv; funext a
  fin_cases a
  · exact h 0 0
  · exact h 0 1
  · exact h 1 0
  · exact h 1 1

theorem segre_injective : Injective segre := by
  intro q q' hqq'
  obtain ⟨i, k, hik⟩ := exists_entry_ne_zero _ (segre q).val.rep_nonzero
  have hik' : (segre q').val.rep (entryIndex i k) ≠ 0 := by rw [← hqq']; exact hik
  rw [← segreRetraction_segre i k q hik, ← segreRetraction_segre i k q' hik']
  congr 1 <;> simp only [hqq']

theorem outerVec_col_row (v : Fin 4 → ℂ) (hv : v 0 * v 3 - v 1 * v 2 = 0) (i k : Fin 2) :
    outerVec (colOf v k) (rowOf v i) = v (entryIndex i k) • v := by
  funext a
  fin_cases i <;> fin_cases k <;> fin_cases a <;> simp [outerVec, colOf, rowOf, entryIndex] <;>
    first | linear_combination hv | linear_combination -hv | ring

end SegreInverse

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section SegreHomeo

theorem segre_surjective : Surjective segre := by
  intro p
  obtain ⟨i, k, hik⟩ := exists_entry_ne_zero _ p.val.rep_nonzero
  refine ⟨(Projectivization.mk ℂ (colOf p.val.rep k) (colOf_ne_zero hik),
    Projectivization.mk ℂ (rowOf p.val.rep i) (rowOf_ne_zero hik)), Subtype.ext ?_⟩
  rw [segre_mk]
  have hq : p.val.rep 0 * p.val.rep 3 - p.val.rep 1 * p.val.rep 2 = 0 := p.property
  conv_rhs => rw [← projMk_rep p.val]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨p.val.rep (entryIndex i k), (outerVec_col_row _ hq i k).symm⟩

theorem continuous_segre : Continuous segre := by
  have hπ := (isOpenQuotientMap_projMk' (n := 1)).prodMap (isOpenQuotientMap_projMk' (n := 1))
  rw [← hπ.continuous_comp_iff]
  have : segre ∘ Prod.map (Projectivization.mk' ℂ) (Projectivization.mk' ℂ) =
      fun q : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} =>
        (⟨Projectivization.mk ℂ (outerVec q.1.val q.2.val) (outerVec_ne_zero q.1.property q.2.property),
          (mk_mem_quadric_iff _).2 (outerVec_quadric _ _)⟩ : ProjectiveQuadric) := by
    funext q
    exact Subtype.ext (segre_mk q.1.property q.2.property)
  rw [this]
  refine Continuous.subtype_mk (continuous_projMk ?_ _) _
  have h1 : Continuous fun q : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} => q.1.val :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun q : {v : Fin 2 → ℂ // v ≠ 0} × {v : Fin 2 → ℂ // v ≠ 0} => q.2.val :=
    continuous_subtype_val.comp continuous_snd
  refine continuous_pi fun a => ?_
  fin_cases a <;> simp [outerVec] <;>
    exact ((continuous_apply _).comp h1).mul ((continuous_apply _).comp h2)

/-- The Segre map as a homeomorphism onto the quadric. -/
def segreHomeo : (Line × Line) ≃ₜ ProjectiveQuadric :=
  continuous_segre.homeoOfEquivCompactToT2 (f := Equiv.ofBijective segre ⟨segre_injective, segre_surjective⟩)

theorem segreHomeo_apply (q : Line × Line) : segreHomeo q = segre q := rfl

end SegreHomeo

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section LineOfVector

open Classical in
/-- The line spanned by a vector (a fixed line for the zero vector). -/
def lineOf2 (w : Fin 2 → ℂ) : Line := if h : w ≠ 0 then Projectivization.mk ℂ w h else projectiveSouth 0

theorem lineOf2_eq {w : Fin 2 → ℂ} (h : w ≠ 0) : lineOf2 w = Projectivization.mk ℂ w h := dif_pos h

theorem lineOf2_smul {w : Fin 2 → ℂ} (h : w ≠ 0) {c : ℂ} (hc : c ≠ 0) : lineOf2 (c • w) = lineOf2 w := by
  have h' : c • w ≠ 0 := smul_ne_zero hc h
  rw [lineOf2_eq h, lineOf2_eq h', projMk_smul h hc h']

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffAt_lineOf2 {F : M → Fin 2 → ℂ} {x : M}
    (hF : ContMDiffAt I 𝓘(ℂ, Fin 2 → ℂ) 1 F x) (h0 : F x ≠ 0) :
    ContMDiffAt I 𝓘(ℂ, ℂ) 1 (lineOf2 ∘ F) x := by
  have hc : ∀ i, ContMDiffAt I 𝓘(ℂ, ℂ) 1 (fun y => F y i) x := fun i => contMDiffAt_pi_space.1 hF i
  have hcont : ∀ i, ContinuousAt (fun y => F y i) x := fun i => (hc i).continuousAt
  have hx : F x 0 ≠ 0 ∨ F x 1 ≠ 0 := by
    by_contra h; push_neg at h
    exact h0 (funext fun i => by fin_cases i; exacts [h.1, h.2])
  have hS : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 projectiveSouth :=
    projectiveLineCharts_standard.2.2.1.of_le (by exact_mod_cast le_top)
  have hN : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 projectiveNorth :=
    projectiveLineCharts_standard.1.of_le (by exact_mod_cast le_top)
  rcases hx with h | h
  · have hev : (lineOf2 ∘ F) =ᶠ[𝓝 x] fun y => projectiveSouth (F y 1 / F y 0) := by
      filter_upwards [(hcont 0).eventually (isOpen_ne.mem_nhds h)] with y hy
      have hy' : F y ≠ 0 := fun h' => hy (by rw [h']; rfl)
      simp only [comp_apply, lineOf2_eq hy']
      exact (projectiveSouth_eq_mk hy).symm
    exact ((hS _).comp x ((hc 1).div₀ (hc 0) h)).congr_of_eventuallyEq hev
  · have hev : (lineOf2 ∘ F) =ᶠ[𝓝 x] fun y => projectiveNorth (F y 0 / F y 1) := by
      filter_upwards [(hcont 1).eventually (isOpen_ne.mem_nhds h)] with y hy
      have hy' : F y ≠ 0 := fun h' => hy (by rw [h']; rfl)
      simp only [comp_apply, lineOf2_eq hy']
      exact (projectiveNorth_eq_mk hy).symm
    exact ((hN _).comp x ((hc 0).div₀ (hc 1) h)).congr_of_eventuallyEq hev

end LineOfVector

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section SegreHolomorphy

theorem lineProduct_contMDiffAt_iff {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace H] {I : ModelWithCorners ℂ F H} [TopologicalSpace N] [ChartedSpace H N]
    (f : Line × Line → N) (q : Line × Line) :
    (letI := lineProductAtlas.charts; ContMDiffAt 𝓘(ℂ, ℂ × ℂ) I 1 f q) ↔
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) I 1 f q := by
  show (letI := lineProductAtlas.charts; ContMDiffAt 𝓘(ℂ, ℂ × ℂ) I 1 f q) ↔ _
  rw [modelWithCornersSelf_prod]
  exact Iff.rfl

theorem lineProduct_contMDiffAt_iff' {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace H] {I : ModelWithCorners ℂ F H} [TopologicalSpace N] [ChartedSpace H N]
    (f : N → Line × Line) (x : N) :
    (letI := lineProductAtlas.charts; ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) 1 f x) ↔
      ContMDiffAt I (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 1 f x := by
  show (letI := lineProductAtlas.charts; ContMDiffAt I 𝓘(ℂ, ℂ × ℂ) 1 f x) ↔ _
  rw [modelWithCornersSelf_prod]
  exact Iff.rfl

theorem segre_chart_contMDiffAt (c₁ c₂ : OpenPartialHomeomorph Line ℂ) (hc₁ : c₁ ∈ atlas ℂ Line)
    (hc₂ : c₂ ∈ atlas ℂ Line) (j : Fin 4) (P : ℂ → ℂ → Fin 3 → ℂ) (q : Line × Line)
    (hq : q.1 ∈ c₁.source ∧ q.2 ∈ c₂.source)
    (hP : ∀ f g : Line × Line → ℂ, ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 f q →
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 g q →
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun q => P (f q) (g q)) q)
    (hid : ∀ l m, l ∈ c₁.source → m ∈ c₂.source →
      (segre (l, m)).val = projectiveThreeChart j (P (c₁ l) (c₂ m))) :
    letI := projectiveThreeAtlas.charts
    ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun q => (segre q).val) q := by
  letI := projectiveThreeAtlas.charts
  have hch : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (projectiveThreeChart j) :=
    (projectiveThreeAtlas_spec.1 j).2.1
  have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 (fun q : Line × Line => c₁ q.1) q :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := 1) (IsManifold.subset_maximalAtlas hc₁)).contMDiffAt
      (c₁.open_source.mem_nhds hq.1)).comp q contMDiffAt_fst
  have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) 1 (fun q : Line × Line => c₂ q.2) q :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := 1) (IsManifold.subset_maximalAtlas hc₂)).contMDiffAt
      (c₂.open_source.mem_nhds hq.2)).comp q contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1
      (fun q : Line × Line => projectiveThreeChart j (P (c₁ q.1) (c₂ q.2))) q :=
    (hch _).comp q (hP _ _ h1 h2)
  refine hc.congr_of_eventuallyEq ?_
  have hO : IsOpen (c₁.source ×ˢ c₂.source) := c₁.open_source.prod c₂.open_source
  filter_upwards [hO.mem_nhds hq] with q' hq'
  exact hid q'.1 q'.2 hq'.1 hq'.2

theorem segre_holomorphic :
    letI := projectiveThreeAtlas.charts
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun q => (segre q).val) := by
  intro q
  have hS : southChart ∈ atlas ℂ Line := Or.inr rfl
  have hN : northChart ∈ atlas ℂ Line := Or.inl rfl
  have hSs : ∀ l, l ∈ southChart.source → ∃ z, l = projectiveSouth z := fun l hl => by
    rw [southChart_source] at hl; obtain ⟨z, rfl⟩ := hl; exact ⟨z, rfl⟩
  have hNs : ∀ l, l ∈ northChart.source → ∃ z, l = projectiveNorth z := fun l hl => by
    rw [northChart_source] at hl; obtain ⟨z, rfl⟩ := hl; exact ⟨z, rfl⟩
  have hv : ∀ x : Fin 4 → ℂ, ∀ hx : x ≠ 0, ∀ j, ∀ y : Fin 3 → ℂ, x = Fin.insertNth j 1 y →
      Projectivization.mk ℂ x hx = projectiveThreeChart j y := by
    intro x hx j y hxy; subst hxy; rfl
  rcases mem_southChart_or_northChart q.1 with h1 | h1 <;>
    rcases mem_southChart_or_northChart q.2 with h2 | h2
  · refine segre_chart_contMDiffAt southChart southChart hS hS 0 (fun z w => ![w, z, z * w]) q
      ⟨h1, h2⟩ (fun f g hf hg => contMDiffAt_pi_space.2 fun a => ?_) (fun l m hl hm => ?_)
    · fin_cases a
      exacts [hg, hf, hf.mul hg]
    · obtain ⟨z, rfl⟩ := hSs l hl; obtain ⟨w, rfl⟩ := hSs m hm
      show (segre (Projectivization.mk ℂ ![1, z] _, Projectivization.mk ℂ ![1, w] _)).val = _
      rw [segre_mk, southChart_projectiveSouth, southChart_projectiveSouth]
      apply hv
      funext a; fin_cases a <;> simp [outerVec] <;> rfl
  · refine segre_chart_contMDiffAt southChart northChart hS hN 1 (fun z w => ![w, z * w, z]) q
      ⟨h1, h2⟩ (fun f g hf hg => contMDiffAt_pi_space.2 fun a => ?_) (fun l m hl hm => ?_)
    · fin_cases a
      exacts [hg, hf.mul hg, hf]
    · obtain ⟨z, rfl⟩ := hSs l hl; obtain ⟨w, rfl⟩ := hNs m hm
      show (segre (Projectivization.mk ℂ ![1, z] _, Projectivization.mk ℂ ![w, 1] _)).val = _
      rw [segre_mk, southChart_projectiveSouth, northChart_projectiveNorth]
      apply hv
      funext a; fin_cases a <;> simp [outerVec] <;> rfl
  · refine segre_chart_contMDiffAt northChart southChart hN hS 2 (fun z w => ![z, z * w, w]) q
      ⟨h1, h2⟩ (fun f g hf hg => contMDiffAt_pi_space.2 fun a => ?_) (fun l m hl hm => ?_)
    · fin_cases a
      exacts [hf, hf.mul hg, hg]
    · obtain ⟨z, rfl⟩ := hNs l hl; obtain ⟨w, rfl⟩ := hSs m hm
      show (segre (Projectivization.mk ℂ ![z, 1] _, Projectivization.mk ℂ ![1, w] _)).val = _
      rw [segre_mk, northChart_projectiveNorth, southChart_projectiveSouth]
      apply hv
      funext a; fin_cases a <;> simp [outerVec] <;> rfl
  · refine segre_chart_contMDiffAt northChart northChart hN hN 3 (fun z w => ![z * w, z, w]) q
      ⟨h1, h2⟩ (fun f g hf hg => contMDiffAt_pi_space.2 fun a => ?_) (fun l m hl hm => ?_)
    · fin_cases a
      exacts [hf.mul hg, hf, hg]
    · obtain ⟨z, rfl⟩ := hNs l hl; obtain ⟨w, rfl⟩ := hNs m hm
      show (segre (Projectivization.mk ℂ ![z, 1] _, Projectivization.mk ℂ ![w, 1] _)).val = _
      rw [segre_mk, northChart_projectiveNorth, northChart_projectiveNorth]
      apply hv
      funext a; fin_cases a <;> simp [outerVec] <;> rfl

theorem rep_projectiveThree_scalar (j : Fin 4) (p : ProjectiveThree) (hp : p.rep j ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ p.rep = c • Fin.insertNth j 1 (projectiveThreeCoord j p) := by
  have h := projectiveThreeChart_coord j p hp
  obtain ⟨c, hc, hrep⟩ := rep_projMk (insertNth_one_ne_zero j (projectiveThreeCoord j p))
  refine ⟨c, hc, ?_⟩
  conv_lhs => rw [← h]
  exact hrep

theorem contMDiffAt_lineOf2_select (i k : Fin 2) (sel : (Fin 4 → ℂ) → Fin 2 → ℂ)
    (hsel : ∀ (c : ℂ) v, sel (c • v) = c • sel v) (hsc : ContDiff ℂ 1 sel)
    (hne : ∀ v : Fin 4 → ℂ, v (entryIndex i k) ≠ 0 → sel v ≠ 0)
    (p : ProjectiveThree) (hp : p.rep (entryIndex i k) ≠ 0) :
    letI := projectiveThreeAtlas.charts
    ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun p : ProjectiveThree => lineOf2 (sel p.rep)) p := by
  letI := projectiveThreeAtlas.charts
  haveI := projectiveThreeAtlas.manifold
  let j := entryIndex i k
  have hcj : projectiveThreeChartFamily j ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 3 → ℂ) 1 ProjectiveThree :=
    (contDiffGroupoid 1 𝓘(ℂ, Fin 3 → ℂ)).subset_maximalAtlas ⟨j, rfl⟩
  have hsrc : (projectiveThreeChartFamily j).source = {p : ProjectiveThree | p.rep j ≠ 0} := rfl
  have hpj : p ∈ (projectiveThreeChartFamily j).source := hp
  have hcoord : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (projectiveThreeCoord j) p :=
    (contMDiffOn_of_mem_maximalAtlas hcj).contMDiffAt
      ((projectiveThreeChartFamily j).open_source.mem_nhds hpj)
  let G : (Fin 3 → ℂ) → Fin 2 → ℂ := fun x => sel (Fin.insertNth j 1 x)
  have hG : ContDiff ℂ 1 G := by
    refine hsc.comp (contDiff_pi.2 fun m => ?_)
    rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨a, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]; exact contDiff_apply ℂ ℂ a
  have hGne : ∀ x, G x ≠ 0 := fun x => hne _ (by simp [G, j])
  have hc := contMDiffAt_lineOf2 ((hG.contMDiff _).comp p hcoord) (hGne _)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(projectiveThreeChartFamily j).open_source.mem_nhds hpj] with p' hp'
  obtain ⟨c, hc0, hrep⟩ := rep_projectiveThree_scalar j p' hp'
  show lineOf2 (sel p'.rep) = lineOf2 (G (projectiveThreeCoord j p'))
  rw [hrep, hsel]
  exact lineOf2_smul (hGne _) hc0

open Classical in
/-- The retraction onto `ℙ¹ × ℙ¹` near points with a nonzero entry `(i, k)`. -/
def segreRetractionTotal (i k : Fin 2) (p : ProjectiveThree) : Line × Line :=
  (lineOf2 (colOf p.rep k), lineOf2 (rowOf p.rep i))

theorem segreRetractionTotal_eq (i k : Fin 2) (p : ProjectiveThree) (hp : p.rep (entryIndex i k) ≠ 0) :
    segreRetractionTotal i k p = segreRetraction i k p hp :=
  Prod.ext (lineOf2_eq _) (lineOf2_eq _)

theorem segreRetraction_holomorphic (i k : Fin 2) (p : ProjectiveThree)
    (hp : p.rep (entryIndex i k) ≠ 0) :
    letI := projectiveThreeAtlas.charts
    ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 1 (segreRetractionTotal i k) p := by
  have h1 := contMDiffAt_lineOf2_select i k (fun v => colOf v k) (fun c v => colOf_smul c v k)
    (by
      refine contDiff_pi.2 fun a => ?_
      fin_cases a <;> simp [colOf] <;> exact contDiff_apply ℂ ℂ _)
    (fun v hv => colOf_ne_zero hv) p hp
  have h2 := contMDiffAt_lineOf2_select i k (fun v => rowOf v i) (fun c v => rowOf_smul c v i)
    (by
      refine contDiff_pi.2 fun a => ?_
      fin_cases a <;> simp [rowOf] <;> exact contDiff_apply ℂ ℂ _)
    (fun v hv => rowOf_ne_zero hv) p hp
  letI := projectiveThreeAtlas.charts
  exact h1.prodMk h2

end SegreHolomorphy

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

theorem segreHomeo_symm_eq (i k : Fin 2) (z : ProjectiveQuadric)
    (hz : z.val.rep (entryIndex i k) ≠ 0) :
    segreHomeo.symm z = segreRetractionTotal i k z.val := by
  have h1 : segre (segreHomeo.symm z) = z := segreHomeo.apply_symm_apply z
  have hz' : (segre (segreHomeo.symm z)).val.rep (entryIndex i k) ≠ 0 := by rw [h1]; exact hz
  rw [segreRetractionTotal_eq i k z.val hz]
  have := segreRetraction_segre i k (segreHomeo.symm z) hz'
  simp only [h1] at this
  exact this.symm

/-- **The Segre isomorphism** of `ℙ¹ × ℙ¹` with the quadric `p₀ p₃ = p₁ p₂`, as reduced spaces. -/
def segreIso : {e : ReducedAnalytic.EvaluatedIso
    (ReducedAnalytic.manifoldEvaluated lineProductAtlas) projectiveQuadricEvaluated //
      ∀ p, e.iso.hom.base p = segre p} := by
  classical
  let mA := manifoldModel lineProductAtlas
  let mB := manifoldSubsetModel projectiveThreeAtlas projectiveQuadricSet
  let h := segreHomeo
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl⟩
  · intro V s
    letI := lineProductAtlas.charts
    haveI := lineProductAtlas.manifold
    letI := projectiveThreeAtlas.charts
    let U : Opens (Line × Line) := (Opens.map (TopCat.isoOfHomeo
      (X := (manifoldEvaluated lineProductAtlas).Space) (Y := projectiveQuadricEvaluated.Space) h).hom).obj V
    have hseg : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun q : Line × Line => (segre q).val) :=
      fun q => (lineProduct_contMDiffAt_iff _ q).2 (segre_holomorphic q)
    have hsm : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 1 (fun y : U => s.val ⟨h y.val, y.property⟩) := by
      intro y
      obtain ⟨W, hW, hyW, H, hH, he⟩ := s.property ⟨h y.val, y.property⟩
      have hH' : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H W := hH
      have hc : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : U => H (segre y'.val).val) y :=
        (hH'.contMDiffAt (hW.mem_nhds hyW)).comp y ((hseg y.val).comp y (contMDiff_subtype_val y))
      refine hc.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : U | (segre y'.val).val ∈ W} :=
        hW.preimage (hseg.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨h y'.val, y'.property⟩ hy').symm
    exact ⟨by exact ⟨fun y => s.val ⟨h y.val, y.property⟩, contMDiff_infty_of_one hsm⟩, rfl⟩
  · intro V t
    letI := lineProductAtlas.charts
    haveI := lineProductAtlas.manifold
    letI := projectiveThreeAtlas.charts
    haveI := projectiveThreeAtlas.manifold
    let U : Opens (Line × Line) := (Opens.map (TopCat.isoOfHomeo
      (X := (manifoldEvaluated lineProductAtlas).Space) (Y := projectiveQuadricEvaluated.Space) h).hom).obj V
    let tf : U → ℂ := mA.val _ t
    have ht : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 1 tf := by
      have h' : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ∞ tf := t.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hmem : ∀ z : V, h.symm z.val ∈ U := fun z => by
      show h (h.symm z.val) ∈ V
      have e1 : h (h.symm z.val) = z.val := h.apply_symm_apply z.val
      rw [e1]; exact z.property
    let sf : V → ℂ := fun z => tf ⟨h.symm z.val, hmem z⟩
    have hsf : sf ∈ manifoldSectionRing projectiveThreeAtlas projectiveQuadricSet V := fun z => by
      obtain ⟨i, k, hik⟩ := exists_entry_ne_zero _ z.val.val.rep_nonzero
      let R := segreRetractionTotal i k
      have hR : ∀ p : ProjectiveThree, p.rep (entryIndex i k) ≠ 0 →
          ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ × ℂ) 1 R p := fun p hp =>
        (lineProduct_contMDiffAt_iff' R p).2 (segreRetraction_holomorphic i k p hp)
      let O : Opens ProjectiveThree := ⟨{p | p.rep (entryIndex i k) ≠ 0 ∧ R p ∈ U}, by
        rw [isOpen_iff_mem_nhds]
        intro p hp
        exact Filter.inter_mem ((isOpen_rep_ne _).mem_nhds hp.1)
          ((hR p hp.1).continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hp.2))⟩
      let H : ProjectiveThree → ℂ := fun p => if hp : R p ∈ U then tf ⟨R p, hp⟩ else 0
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ × ℂ) 1 (fun p : O => (⟨R p.val, p.property.2⟩ : U)) := by
        refine (ComplexManifold.holomorphic_into_open_iff U _).2 fun p => ?_
        exact (hR p.val p.property.1).comp p (contMDiff_subtype_val p)
      have hres : (fun p : O => H p.val) = tf ∘ fun p : O => (⟨R p.val, p.property.2⟩ : U) :=
        funext fun p => dif_pos p.property.2
      have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun p : O => H p.val) := by
        rw [hres]; exact ht.comp hρ
      have hHO : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 H O := fun p hp => by
        have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun p : O => H p.val) ⟨p, hp⟩ := hc _
        rw [contMDiffAt_subtype_iff] at h1
        exact h1.contMDiffWithinAt
      have hRz : ∀ z' : V, z'.val.val.rep (entryIndex i k) ≠ 0 → R z'.val.val = h.symm z'.val :=
        fun z' hz' => (segreHomeo_symm_eq i k z'.val hz').symm
      refine ⟨O, O.isOpen, ⟨hik, ?_⟩, H, hHO, fun z' hz' => ?_⟩
      · rw [hRz z hik]; exact hmem z
      · show (if hp : R z'.val.val ∈ U then tf ⟨R z'.val.val, hp⟩ else 0) = tf ⟨h.symm z'.val, hmem z'⟩
        rw [dif_pos hz'.2]
        exact congrArg tf (Subtype.ext (hRz z' hz'.1))
    refine ⟨⟨sf, hsf⟩, ?_⟩
    funext y
    show tf y = tf ⟨h.symm (h y.val), _⟩
    exact congrArg tf (Subtype.ext (h.symm_apply_apply y.val).symm)

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

theorem range_eq_col_line {A : Mat} (hA : A.det = 0) (k : Fin 2) (hk : A.col k ≠ 0) :
    LinearMap.range (Matrix.toLin' A) = (Projectivization.mk ℂ (A.col k) hk).submodule := by
  refine le_antisymm (range_le_of_col hA k hk) ?_
  rw [Projectivization.submodule_mk, Submodule.span_le, Set.singleton_subset_iff]
  refine ⟨Pi.single k 1, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]

theorem colOf_matVec (A : Mat) (k : Fin 2) : colOf (matVec A) k = A.col k := by
  funext a; fin_cases k <;> fin_cases a <;> rfl

theorem rowOf_matVec (A : Mat) (i : Fin 2) : rowOf (matVec A) i = A.transpose.col i := by
  funext a; fin_cases i <;> fin_cases a <;> rfl

theorem segreInverse_ordered (A : Node) (h : A.val ≠ 0) :
    let p := segreIso.val.iso.inv.base (projectiveMatrix A h)
    p.1.submodule = LinearMap.range (Matrix.toLin' A.val) ∧
    p.2.submodule = LinearMap.range (Matrix.toLin' A.val.transpose) := by
  intro p
  have hp : p = segreHomeo.symm (projectiveMatrix A h) := rfl
  have hne : matVec A.val ≠ 0 := by
    intro h0; apply h
    rw [← vecMat_matVec A.val, h0]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨c, hc, hrep⟩ := rep_projMk hne
  have hrep' : (projectiveMatrix A h).val.rep = c • matVec A.val := hrep
  have hentry : ∃ i k : Fin 2, A.val i k ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_col_ne_zero h
    by_contra hcon; push_neg at hcon
    exact hk (funext fun i => hcon i k)
  obtain ⟨i, k, hik⟩ := hentry
  have hrik : (projectiveMatrix A h).val.rep (entryIndex i k) ≠ 0 := by
    rw [hrep']
    simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc ?_
    fin_cases i <;> fin_cases k <;> exact hik
  rw [hp, segreHomeo_symm_eq i k _ hrik]
  have hcol : A.val.col k ≠ 0 := col_ne_zero_of_entry hik
  have hrow : A.val.transpose.col i ≠ 0 := fun h0 => hik (congrFun h0 k)
  have hdT : A.val.transpose.det = 0 := by rw [Matrix.det_transpose]; exact A.property
  constructor
  · show (lineOf2 (colOf (projectiveMatrix A h).val.rep k)).submodule = _
    rw [hrep', colOf_smul, colOf_matVec, lineOf2_smul hcol hc, lineOf2_eq hcol,
      range_eq_col_line A.property k hcol]
  · show (lineOf2 (rowOf (projectiveMatrix A h).val.rep i)).submodule = _
    rw [hrep', rowOf_smul, rowOf_matVec, lineOf2_smul hrow hc, lineOf2_eq hrow,
      range_eq_col_line hdT i hrow]

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The flop off the zero fibres: from the column resolution to the row resolution. -/
def puncturedFlop : columnPuncture ≃ₜ rowPuncture :=
  puncturedColumnInverse.val.symm.trans puncturedRowInverse.val

/-- The punctured flop is an isomorphism of reduced spaces. -/
def puncturedFlopHol : {e : ReducedAnalytic.EvaluatedIso
    ((ReducedAnalytic.manifoldEvaluated columnAtlas).restrict columnPuncture)
    ((ReducedAnalytic.manifoldEvaluated rowAtlas).restrict rowPuncture) //
      ∀ p, e.iso.hom.base p = puncturedFlop p} :=
  ⟨puncturedColumnIso.val.symm.trans puncturedRowIso.val, fun _ => rfl⟩

theorem flopOverIdentity (x : columnPuncture) :
    rowProjection (puncturedFlop x).val = columnProjection x.val := rfl

/-- The transposition of the incidence varieties over the transposition of the node. -/
def basedTranspose : ColumnIncidence ≃ₜ RowIncidence where
  toFun p := ⟨(⟨p.val.1.val.transpose,by rw [Matrix.det_transpose]; exact p.val.1.property⟩,p.val.2),by
    show LinearMap.range (Matrix.toLin' p.val.1.val.transpose.transpose) ≤ p.val.2.submodule
    rw [Matrix.transpose_transpose]; exact p.property⟩
  invFun p := ⟨(⟨p.val.1.val.transpose,by rw [Matrix.det_transpose]; exact p.val.1.property⟩,p.val.2),
    p.property⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) rfl)
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (Matrix.transpose_transpose _)) rfl)
  continuous_toFun := rowColumnHomeo.symm.continuous
  continuous_invFun := rowColumnHomeo.continuous

theorem basedTranspose_eq : basedTranspose = rowColumnHomeo.symm := Homeomorph.ext fun _ => rfl

theorem basedTranspose_biholomorphic : Bihol columnAtlas.charts rowAtlas.charts basedTranspose := by
  rw [basedTranspose_eq]
  exact Bihol.symm _ _ rowColumnHomeo_bihol

theorem transposeProjectionSquare (x : ColumnIncidence) :
    (rowProjection (basedTranspose x)).val = (columnProjection x).val.transpose := rfl

section NoExtension

theorem rep_mem_submodule (l : Line) : l.rep ∈ l.submodule := by
  have hl : l.submodule = Submodule.span ℂ {l.rep} := by
    conv_lhs => rw [← projMk_rep l]
    exact Projectivization.submodule_mk _ _
  rw [hl]; exact Submodule.mem_span_singleton_self _

/-- The rank-one matrix `t · l mᵀ`. -/
def rankOneMat (t : ℂ) (l m : Fin 2 → ℂ) : Mat := Matrix.of fun i j => t * (l i * m j)

theorem rankOneMat_det (t : ℂ) (l m : Fin 2 → ℂ) : (rankOneMat t l m).det = 0 := by
  rw [Matrix.det_fin_two]; simp [rankOneMat]; ring

theorem rankOneMat_col (t : ℂ) (l : Line) (m : Fin 2 → ℂ) :
    LinearMap.range (Matrix.toLin' (rankOneMat t l.rep m)) ≤ l.submodule := by
  refine (range_toLin'_le_iff _ _).2 fun j => ?_
  have : (rankOneMat t l.rep m).col j = (t * m j) • l.rep := by
    funext i; simp [rankOneMat, Matrix.col]; ring
  rw [this]
  exact Submodule.smul_mem _ _ (rep_mem_submodule l)

theorem rankOneMat_row (t : ℂ) (l : Fin 2 → ℂ) (m : Line) :
    LinearMap.range (Matrix.toLin' (rankOneMat t l m.rep).transpose) ≤ m.submodule := by
  refine (range_toLin'_le_iff _ _).2 fun j => ?_
  have : (rankOneMat t l m.rep).transpose.col j = (t * l j) • m.rep := by
    funext i; simp [rankOneMat, Matrix.col]; ring
  rw [this]
  exact Submodule.smul_mem _ _ (rep_mem_submodule m)

theorem continuous_rankOneMat (l m : Fin 2 → ℂ) : Continuous fun t : ℂ => rankOneMat t l m :=
  (contDiff_mat_of fun i j => by
    simp only [rankOneMat, Matrix.of_apply]; fun_prop).continuous

theorem rankOneMat_ne_zero {t : ℂ} (ht : t ≠ 0) (l m : Line) : rankOneMat t l.rep m.rep ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, l.rep i ≠ 0 := by
    by_contra hc; push_neg at hc; exact l.rep_nonzero (funext hc)
  obtain ⟨j, hj⟩ : ∃ j, m.rep j ≠ 0 := by
    by_contra hc; push_neg at hc; exact m.rep_nonzero (funext hc)
  have := congrFun (congrFun h i) j
  simp [rankOneMat] at this
  tauto

end NoExtension

theorem noContinuousFlopExtension : ¬ ∃ f : ColumnIncidence → RowIncidence,
    Continuous f ∧ ∀ x : columnPuncture, f x.val = (puncturedFlop x).val := by
  rintro ⟨f, hf, hext⟩
  have key : ∀ l m : Line, f (columnZero l) = rowZero m := by
    intro l m
    let p : ℂ → ColumnIncidence := fun t =>
      ⟨(⟨rankOneMat t l.rep m.rep, rankOneMat_det t _ _⟩, l), rankOneMat_col t l m.rep⟩
    let q : ℂ → RowIncidence := fun t =>
      ⟨(⟨rankOneMat t l.rep m.rep, rankOneMat_det t _ _⟩, m), rankOneMat_row t l.rep m⟩
    have hp : Continuous p := Continuous.subtype_mk ((Continuous.subtype_mk
      (continuous_rankOneMat _ _) _).prodMk continuous_const) _
    have hq : Continuous q := Continuous.subtype_mk ((Continuous.subtype_mk
      (continuous_rankOneMat _ _) _).prodMk continuous_const) _
    have hp0 : p 0 = columnZero l := Subtype.ext (Prod.ext (Subtype.ext (by
      ext i j; simp [p, rankOneMat, columnZero])) rfl)
    have hq0 : q 0 = rowZero m := Subtype.ext (Prod.ext (Subtype.ext (by
      ext i j; simp [q, rankOneMat, rowZero])) rfl)
    have hfq : ∀ t, t ≠ 0 → f (p t) = q t := fun t ht => by
      have hmem : p t ∈ columnPuncture := rankOneMat_ne_zero ht l m
      have := hext ⟨p t, hmem⟩
      refine this.trans (Subtype.ext (Prod.ext rfl ?_))
      exact lineOfMat_unique (nodeTranspose (p t).val.1).property
        (nodeTranspose_ne_zero hmem) (rankOneMat_row t l.rep m)
    have h1 : Filter.Tendsto (f ∘ p) (𝓝[≠] 0) (𝓝 (f (p 0))) :=
      ((hf.comp hp).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (f ∘ p) (𝓝[≠] 0) (𝓝 (q 0)) := by
      refine ((hq.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hfq t ht).symm
    rw [← hp0, ← hq0]
    exact tendsto_nhds_unique h1 h2
  have h := (key (projectiveSouth 0) (projectiveSouth 0)).symm.trans (key (projectiveSouth 0) (projectiveNorth 0))
  have h' := congrArg (fun r : RowIncidence => r.val.2) h
  simp only [rowZero] at h'
  have := (mem_range_projectiveNorth (projectiveSouth 0)).1 (h' ▸ ⟨0, rfl⟩)
  have h1 : (projectiveSouth (0:ℂ)).rep 1 = 0 := by
    rw [projectiveSouth, rep_projMk_eq_zero_iff]; simp
  exact this h1

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The orthogonal projector onto a line. -/
def lineProjector (l : Line) : Mat := Matrix.of (Geometry.Toric.A2.projector l)

/-- Hermitian idempotents of rank one. -/
abbrev RankOneProjector := {P : Mat // P*P=P ∧ P.conjTranspose=P ∧
  Module.finrank ℂ (LinearMap.range (Matrix.toLin' P))=1}

section VecProjector

/-- The squared length as a complex number. -/
theorem vecNormSq_complex (s : Fin 2 → ℂ) :
    ((vecNormSq s : ℝ) : ℂ) = ∑ k, star (s k) * s k := by
  rw [vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem vecNormSq_ne (s : Fin 2 → ℂ) (hs : s ≠ 0) : ((vecNormSq s : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (vecNormSq_pos hs).ne'

theorem vecProjector_mulVec (s : Fin 2 → ℂ) (hs : s ≠ 0) (w : Fin 2 → ℂ) :
    (Matrix.of (vecProjector s)).mulVec w =
      ((∑ k, star (s k) * w k) / ((vecNormSq s : ℝ) : ℂ)) • s := by
  have h := vecNormSq_ne s hs
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vecProjector, Pi.smul_apply, smul_eq_mul,
    Complex.star_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero]
  field_simp

theorem vecProjector_self (s : Fin 2 → ℂ) (hs : s ≠ 0) :
    (Matrix.of (vecProjector s)).mulVec s = s := by
  rw [vecProjector_mulVec s hs, ← vecNormSq_complex, div_self (vecNormSq_ne s hs), one_smul]

theorem vecProjector_idem (s : Fin 2 → ℂ) (hs : s ≠ 0) :
    Matrix.of (vecProjector s) * Matrix.of (vecProjector s) = Matrix.of (vecProjector s) := by
  ext i j
  have h := vecNormSq_ne s hs
  have hN := vecNormSq_complex s
  simp only [Matrix.mul_apply, Matrix.of_apply, vecProjector, Fin.sum_univ_two]
  rw [hN] at h ⊢
  simp only [Complex.star_def] at h ⊢
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at h ⊢
  field_simp

theorem vecProjector_herm (s : Fin 2 → ℂ) :
    (Matrix.of (vecProjector s)).conjTranspose = Matrix.of (vecProjector s) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, vecProjector, star_div₀, star_mul',
    Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem vecProjector_range (s : Fin 2 → ℂ) (hs : s ≠ 0) :
    LinearMap.range (Matrix.toLin' (Matrix.of (vecProjector s))) = Submodule.span ℂ {s} := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, vecProjector_mulVec s hs]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨s, by rw [Matrix.toLin'_apply, vecProjector_self s hs]⟩

end VecProjector

theorem lineProjector_mk (s : Fin 2 → ℂ) (hs : s ≠ 0) :
    lineProjector (Projectivization.mk ℂ s hs) = Matrix.of (vecProjector s) := rfl

theorem lineProjector_spec (l : Line) :
    lineProjector l * lineProjector l = lineProjector l ∧
    (lineProjector l).conjTranspose = lineProjector l ∧
    LinearMap.range (Matrix.toLin' (lineProjector l)) = l.submodule := by
  induction l using Projectivization.ind with
  | h s hs =>
    rw [lineProjector_mk, Projectivization.submodule_mk]
    exact ⟨vecProjector_idem s hs, vecProjector_herm s, vecProjector_range s hs⟩

/-- The projector of a line as a rank-one Hermitian idempotent. -/
def hermitianProjector (l : Line) : RankOneProjector := ⟨lineProjector l,by
  obtain ⟨h1, h2, h3⟩ := lineProjector_spec l
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  conv_lhs => rw [← projMk_rep l]
  rw [Projectivization.submodule_mk, finrank_span_singleton l.rep_nonzero]⟩

theorem hermitianProjector_formula (l : Line) (s : Fin 2 → ℂ) (hs : s ≠ 0)
    (hl : l.submodule = Submodule.span ℂ {s}) :
    ∀ i j, (hermitianProjector l).val i j = s i * star (s j) / ∑ k, star (s k)*s k := by
  have hl' : l = Projectivization.mk ℂ s hs := by
    apply Projectivization.submodule_injective
    rw [hl, Projectivization.submodule_mk]
  intro i j
  subst hl'
  show vecProjector s i j = _
  rw [vecProjector, vecNormSq_complex]
  rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section ProjectorLine

theorem rankOneProjector_ne_zero (P : RankOneProjector) : P.val ≠ 0 := by
  intro h
  have := P.property.2.2
  rw [h, map_zero, LinearMap.range_zero, finrank_bot] at this
  exact zero_ne_one this

theorem rankOneProjector_det (P : RankOneProjector) : P.val.det = 0 := by
  by_contra hd
  have hu : IsUnit P.val := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  have htop : LinearMap.range (Matrix.toLin' P.val) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨P.val⁻¹.mulVec w, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mulVec]
  have := P.property.2.2
  rw [htop, finrank_top, Module.finrank_fin_fun] at this
  norm_num at this

/-- The line of a rank-one projector: its image. -/
def projectorLine (P : RankOneProjector) : Line := lineOfMat P.val

theorem projectorLine_submodule (P : RankOneProjector) :
    (projectorLine P).submodule = LinearMap.range (Matrix.toLin' P.val) := by
  have hle := lineOfMat_spec (rankOneProjector_det P) (rankOneProjector_ne_zero P)
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [P.property.2.2]
  conv_rhs => rw [← projMk_rep (projectorLine P)]
  rw [Projectivization.submodule_mk, finrank_span_singleton (projectorLine P).rep_nonzero]

theorem projectorLine_coordinates (P : RankOneProjector) :
    (projectorLine P).submodule = LinearMap.range (Matrix.toLin' P.val) ∧
    (0 < (P.val 0 0).re → projectorLine P = Geometry.Toric.A2.projectiveSouth (P.val 1 0 / P.val 0 0)) ∧
    (0 < (P.val 1 1).re → projectorLine P = Geometry.Toric.A2.projectiveNorth (P.val 0 1 / P.val 1 1)) := by
  refine ⟨projectorLine_submodule P, fun h => ?_, fun h => ?_⟩
  · have h0 : P.val 0 0 ≠ 0 := fun h' => by rw [h'] at h; simp at h
    have hc : P.val.col 0 ≠ 0 := col_ne_zero_of_entry h0
    rw [projectorLine, lineOfMat_eq_col (rankOneProjector_det P) 0 hc]
    exact (projectiveSouth_eq_mk (v := P.val.col 0) h0).symm
  · have h1 : P.val 1 1 ≠ 0 := fun h' => by rw [h'] at h; simp at h
    have hc : P.val.col 1 ≠ 0 := col_ne_zero_of_entry h1
    rw [projectorLine, lineOfMat_eq_col (rankOneProjector_det P) 1 hc]
    exact (projectiveNorth_eq_mk (v := P.val.col 1) h1).symm

end ProjectorLine

theorem lineProjector_fix (l : Line) (w : Fin 2 → ℂ) (hw : w ∈ l.submodule) :
    (lineProjector l).mulVec w = w := by
  induction l using Projectivization.ind with
  | h s hs =>
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
    obtain ⟨a, rfl⟩ := hw
    rw [lineProjector_mk, Matrix.mulVec_smul, vecProjector_self s hs]

theorem hermitianIncidence_iff (A : Mat) (l : Line) :
    LinearMap.range (Matrix.toLin' A) ≤ l.submodule ↔ lineProjector l * A=A := by
  constructor
  · intro h
    have hc := (range_toLin'_le_iff A l).1 h
    ext i j
    have := congrFun (lineProjector_fix l _ (hc j)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col] using this
  · intro h
    refine (range_toLin'_le_iff A l).2 fun j => ?_
    have hcol : A.col j = (lineProjector l).mulVec (A.col j) := by
      funext i
      have := congrFun (congrFun h i) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col] using this.symm
    rw [hcol, ← (lineProjector_spec l).2.2]
    exact ⟨A.col j, rfl⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section ProjectorUniqueness

theorem mul_eq_of_range_le (P Q : Mat) (hQ : Q * Q = Q)
    (h : LinearMap.range (Matrix.toLin' P) ≤ LinearMap.range (Matrix.toLin' Q)) : Q * P = P := by
  ext i j
  obtain ⟨w, hw⟩ := h ⟨Pi.single j 1, rfl⟩
  have hcol : P.col j = Q.mulVec w := by
    rw [Matrix.toLin'_apply] at hw
    rw [hw, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  have : Q.mulVec (P.col j) = P.col j := by
    rw [hcol, Matrix.mulVec_mulVec, hQ]
  have := congrFun this i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col] using this

theorem hermitian_idem_eq (P Q : Mat) (hP : P * P = P) (hQ : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hr : LinearMap.range (Matrix.toLin' P) = LinearMap.range (Matrix.toLin' Q)) : P = Q := by
  have h1 : Q * P = P := mul_eq_of_range_le P Q hQ hr.le
  have h2 : P * Q = Q := mul_eq_of_range_le Q P hP hr.ge
  calc P = P.conjTranspose := hPh.symm
    _ = (Q * P).conjTranspose := by rw [h1]
    _ = P.conjTranspose * Q.conjTranspose := Matrix.conjTranspose_mul _ _
    _ = P * Q := by rw [hPh, hQh]
    _ = Q := h2

theorem hermitianProjector_projectorLine (P : RankOneProjector) :
    hermitianProjector (projectorLine P) = P := by
  obtain ⟨h1, h2, h3⟩ := lineProjector_spec (projectorLine P)
  apply Subtype.ext
  refine hermitian_idem_eq _ _ h1 P.property.1 h2 P.property.2.1 ?_
  exact h3.trans (projectorLine_submodule P)

theorem projectorLine_hermitianProjector (l : Line) : projectorLine (hermitianProjector l) = l := by
  apply Projectivization.submodule_injective
  rw [projectorLine_submodule]
  exact (lineProjector_spec l).2.2

end ProjectorUniqueness

/-- The chart `z ↦ P([1 : z])`. -/
def projectorNorth (z : ℂ) : RankOneProjector := hermitianProjector (Geometry.Toric.A2.projectiveSouth z)

/-- The chart `w ↦ P([w : 1])`. -/
def projectorSouth (w : ℂ) : RankOneProjector := hermitianProjector (Geometry.Toric.A2.projectiveNorth w)

section ProjectorCharts

theorem projectorNorth_val (z : ℂ) :
    (projectorNorth z).val = Matrix.of (vecProjector ![1, z]) := rfl

theorem projectorSouth_val (w : ℂ) :
    (projectorSouth w).val = Matrix.of (vecProjector ![w, 1]) := rfl

theorem vecNormSq_north (z : ℂ) : ((vecNormSq ![1, z] : ℝ) : ℂ) = 1 + z * star z := by
  rw [vecNormSq_complex]; simp [Fin.sum_univ_two, mul_comm]

theorem vecNormSq_south (w : ℂ) : ((vecNormSq ![w, 1] : ℝ) : ℂ) = w * star w + 1 := by
  rw [vecNormSq_complex]; simp [Fin.sum_univ_two, mul_comm]

theorem one_add_normSq_ne (z : ℂ) : (1 : ℂ) + z * star z ≠ 0 := by
  rw [← vecNormSq_north]; exact vecNormSq_ne _ (by simp)

theorem projectorNorth_entry (z : ℂ) :
    (projectorNorth z).val 0 0 = 1 / (1 + z * star z) ∧
    (projectorNorth z).val 1 0 = z / (1 + z * star z) ∧
    (projectorNorth z).val 0 1 = star z / (1 + z * star z) ∧
    (projectorNorth z).val 1 1 = z * star z / (1 + z * star z) := by
  simp only [projectorNorth_val, Matrix.of_apply, vecProjector, vecNormSq_north]
  simp [Complex.star_def]

theorem projectorSouth_entry (w : ℂ) :
    (projectorSouth w).val 1 1 = 1 / (w * star w + 1) ∧
    (projectorSouth w).val 0 1 = w / (w * star w + 1) ∧
    (projectorSouth w).val 1 0 = star w / (w * star w + 1) ∧
    (projectorSouth w).val 0 0 = w * star w / (w * star w + 1) := by
  simp only [projectorSouth_val, Matrix.of_apply, vecProjector, vecNormSq_south]
  simp [Complex.star_def]

theorem re_one_div_pos (z : ℂ) : 0 < (1 / (1 + z * star z)).re := by
  have : (1 + z * star z) = ((1 + Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  rw [this, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z))

theorem projectorNorth_coord (z : ℂ) :
    (projectorNorth z).val 1 0 / (projectorNorth z).val 0 0 = z := by
  obtain ⟨h0, h1, -, -⟩ := projectorNorth_entry z
  rw [h0, h1]
  have := one_add_normSq_ne z
  field_simp

theorem projectorSouth_coord (w : ℂ) :
    (projectorSouth w).val 0 1 / (projectorSouth w).val 1 1 = w := by
  obtain ⟨h0, h1, -, -⟩ := projectorSouth_entry w
  rw [h0, h1]
  have : w * star w + 1 ≠ 0 := by rw [add_comm]; exact one_add_normSq_ne w
  field_simp

theorem projectorNorth_of_coord (P : RankOneProjector) (hP : 0 < (P.val 0 0).re) :
    projectorNorth (P.val 1 0 / P.val 0 0) = P := by
  rw [projectorNorth, ← (projectorLine_coordinates P).2.1 hP, hermitianProjector_projectorLine]

theorem projectorSouth_of_coord (P : RankOneProjector) (hP : 0 < (P.val 1 1).re) :
    projectorSouth (P.val 0 1 / P.val 1 1) = P := by
  rw [projectorSouth, ← (projectorLine_coordinates P).2.2 hP, hermitianProjector_projectorLine]

theorem continuous_projectorEntry (i j : Fin 2) : Continuous fun P : RankOneProjector => P.val i j :=
  (continuous_subtype_val).matrix_elem i j

theorem continuous_hermitianProjector : Continuous hermitianProjector :=
  Continuous.subtype_mk (show Continuous fun l : Line => Matrix.of (projector l) from
    continuous_projector) _

theorem isOpen_north_domain : IsOpen {P : RankOneProjector | 0 < (P.val 0 0).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_projectorEntry 0 0))

theorem isOpen_south_domain : IsOpen {P : RankOneProjector | 0 < (P.val 1 1).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_projectorEntry 1 1))

/-- The north chart of the projector space. -/
def projectorNorthChart : OpenPartialHomeomorph RankOneProjector ℂ :=
  parametrizationChart projectorNorth (fun P => P.val 1 0 / P.val 0 0)
    {P | 0 < (P.val 0 0).re} isOpen_north_domain
    (fun z => by show 0 < ((projectorNorth z).val 0 0).re; rw [(projectorNorth_entry z).1]; exact re_one_div_pos z)
    projectorNorth_coord projectorNorth_of_coord
    (continuous_hermitianProjector.comp continuous_projectiveSouth)
    ((continuous_projectorEntry 1 0).continuousOn.div (continuous_projectorEntry 0 0).continuousOn
      fun P hP h0 => by rw [Set.mem_setOf_eq, h0] at hP; simp at hP)

/-- The south chart of the projector space. -/
def projectorSouthChart : OpenPartialHomeomorph RankOneProjector ℂ :=
  parametrizationChart projectorSouth (fun P => P.val 0 1 / P.val 1 1)
    {P | 0 < (P.val 1 1).re} isOpen_south_domain
    (fun w => by
      show 0 < ((projectorSouth w).val 1 1).re
      rw [(projectorSouth_entry w).1, add_comm]; exact re_one_div_pos w)
    projectorSouth_coord projectorSouth_of_coord
    (continuous_hermitianProjector.comp continuous_projectiveNorth)
    ((continuous_projectorEntry 0 1).continuousOn.div (continuous_projectorEntry 1 1).continuousOn
      fun P hP h0 => by rw [Set.mem_setOf_eq, h0] at hP; simp at hP)

end ProjectorCharts

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- A smooth real atlas. -/
structure RealAtlas (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type v) [TopologicalSpace M] where
  charts : ChartedSpace E M
  smooth : @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ,E) ∞ M _ charts

section ProjectorAtlas

theorem vecProjector_diag_re (s : Fin 2 → ℂ) (i : Fin 2) :
    (vecProjector s i i).re = Complex.normSq (s i) / vecNormSq s := by
  rw [vecProjector, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re]

theorem projector_cover (P : RankOneProjector) : 0 < (P.val 0 0).re ∨ 0 < (P.val 1 1).re := by
  have hP := hermitianProjector_projectorLine P
  set l := projectorLine P
  have hs := l.rep_nonzero
  have hval : P.val = Matrix.of (vecProjector l.rep) := by
    rw [← hP]
    show lineProjector l = _
    conv_lhs => rw [← projMk_rep l]
    rfl
  rw [hval]
  simp only [Matrix.of_apply, vecProjector_diag_re]
  have hN := vecNormSq_pos hs
  have hsum : vecNormSq l.rep = Complex.normSq (l.rep 0) + Complex.normSq (l.rep 1) := by
    simp [vecNormSq, Fin.sum_univ_two]
  by_contra h
  push_neg at h
  have h0 : Complex.normSq (l.rep 0) / vecNormSq l.rep ≤ 0 := h.1
  have h1 : Complex.normSq (l.rep 1) / vecNormSq l.rep ≤ 0 := h.2
  rw [div_le_iff₀ hN, zero_mul] at h0 h1
  have : vecNormSq l.rep ≤ 0 := by rw [hsum]; linarith
  linarith

/-- The two charts of the projector space. -/
def projectorChartFamily : Bool → OpenPartialHomeomorph RankOneProjector ℂ
  | true => projectorNorthChart
  | false => projectorSouthChart

theorem projector_covered (P : RankOneProjector) : ∃ i, P ∈ (projectorChartFamily i).source := by
  rcases projector_cover P with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

theorem projectorNorth_mem_south (z : ℂ) :
    projectorNorth z ∈ projectorSouthChart.source ↔ z ≠ 0 := by
  show 0 < ((projectorNorth z).val 1 1).re ↔ _
  rw [(projectorNorth_entry z).2.2.2]
  constructor
  · intro h hz; rw [hz] at h; simp at h
  · intro hz
    have : z * star z / (1 + z * star z) = ((Complex.normSq z / (1 + Complex.normSq z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self,
        mul_comm]; rfl
    rw [this, Complex.ofReal_re]
    exact div_pos (Complex.normSq_pos.2 hz) (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z))

theorem projectorSouth_mem_north (w : ℂ) :
    projectorSouth w ∈ projectorNorthChart.source ↔ w ≠ 0 := by
  show 0 < ((projectorSouth w).val 0 0).re ↔ _
  rw [(projectorSouth_entry w).2.2.2]
  constructor
  · intro h hw; rw [hw] at h; simp at h
  · intro hw
    have : w * star w / (w * star w + 1) = ((Complex.normSq w / (Complex.normSq w + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self,
        mul_comm]; rfl
    rw [this, Complex.ofReal_re]
    exact div_pos (Complex.normSq_pos.2 hw) (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg w) one_pos)

theorem projectorNorth_south_coord (z : ℂ) (hz : z ≠ 0) :
    (projectorNorth z).val 0 1 / (projectorNorth z).val 1 1 = z⁻¹ := by
  obtain ⟨-, -, h2, h3⟩ := projectorNorth_entry z
  rw [h2, h3]
  have h1 := one_add_normSq_ne z
  have h1' : 1 + star z * z ≠ 0 := by rw [mul_comm]; exact h1
  have hs : star z ≠ 0 := by simpa using hz
  field_simp

theorem projectorSouth_north_coord (w : ℂ) (hw : w ≠ 0) :
    (projectorSouth w).val 1 0 / (projectorSouth w).val 0 0 = w⁻¹ := by
  obtain ⟨-, -, h2, h3⟩ := projectorSouth_entry w
  rw [h2, h3]
  have h1 : w * star w + 1 ≠ 0 := by rw [add_comm]; exact one_add_normSq_ne w
  have h1' : star w * w + 1 ≠ 0 := by rw [mul_comm]; exact h1
  have hs : star w ≠ 0 := by simpa using hw
  field_simp

theorem projector_transitions (i j : Bool) :
    ContDiffOn ℝ ∞ ((projectorChartFamily i).symm.trans (projectorChartFamily j))
      ((projectorChartFamily i).symm.trans (projectorChartFamily j)).source := by
  have hinv : ContDiffOn ℝ ∞ (fun z : ℂ => z⁻¹) {z | z ≠ 0} :=
    (contDiffOn_inv ℂ).restrict_scalars ℝ
  cases i <;> cases j
  · exact contDiffOn_id.congr fun w _ => projectorSouth_coord w
  · refine (hinv.mono fun w hw => (projectorSouth_mem_north w).1 hw.2).congr fun w hw => ?_
    exact projectorSouth_north_coord w ((projectorSouth_mem_north w).1 hw.2)
  · refine (hinv.mono fun z hz => (projectorNorth_mem_south z).1 hz.2).congr fun z hz => ?_
    exact projectorNorth_south_coord z ((projectorNorth_mem_south z).1 hz.2)
  · exact contDiffOn_id.congr fun z _ => projectorNorth_coord z

end ProjectorAtlas

/-- The smooth real structure of the projector space by its two charts. -/
def projectorRealAtlas : RealAtlas ℂ RankOneProjector :=
  ⟨ComplexManifold.coverAtlas projectorChartFamily projector_covered, by
    refine @isManifold_of_contDiffOn ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ RankOneProjector _
      (ComplexManifold.coverAtlas projectorChartFamily projector_covered) ?_
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, Function.id_comp, Function.comp_id]
    exact projector_transitions i j⟩

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section RealFromComplex

/-- A holomorphic map is real smooth. -/
theorem contMDiffAt_real_of_complex {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N} {x : M} {n : ℕ∞}
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 : ContDiffWithinAt ℂ n (extChartAt 𝓘(ℂ, F) (f x) ∘ f ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (range 𝓘(ℂ, E)) (extChartAt 𝓘(ℂ, E) x x) := h.2
  exact ContDiffWithinAt.restrict_scalars ℝ h2

/-- In finite dimension a complex manifold is a smooth real manifold. -/
theorem isManifold_real_of_complex {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] :
    IsManifold 𝓘(ℝ, E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (contDiffGroupoid 1 𝓘(ℂ,E)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, inter_univ, preimage_id_eq, Function.id_comp, Function.comp_id] at h1 ⊢
  exact (ComplexManifold.contDiffOn_infty_of_one (e.symm ≫ₕ e').open_source h1).restrict_scalars ℝ

end RealFromComplex

section ProjectorSmooth

theorem projectorChart_mem (i : Bool) :
    letI := projectorRealAtlas.charts
    projectorChartFamily i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ RankOneProjector := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  exact (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)).subset_maximalAtlas ⟨i, rfl⟩

theorem projectorNorth_contMDiff :
    letI := projectorRealAtlas.charts
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectorNorth := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  have h := contMDiffOn_symm_of_mem_maximalAtlas (projectorChart_mem true)
  have ht : (projectorChartFamily true).target = univ := rfl
  rw [ht, contMDiffOn_univ] at h
  exact h

theorem projectorSouth_contMDiff :
    letI := projectorRealAtlas.charts
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectorSouth := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  have h := contMDiffOn_symm_of_mem_maximalAtlas (projectorChart_mem false)
  have ht : (projectorChartFamily false).target = univ := rfl
  rw [ht, contMDiffOn_univ] at h
  exact h

theorem contDiff_star_real : ContDiff ℝ ∞ (fun z : ℂ => star z) := Complex.conjCLE.contDiff

theorem contDiff_real_div {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ z, g z ≠ 0) : ContDiff ℝ ∞ (fun z => f z / g z) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem projectorNorth_entry_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z => (projectorNorth z).val i j) := by
  have hden : ∀ z : ℂ, 1 + z * star z ≠ 0 := one_add_normSq_ne
  have hD : ContDiff ℝ ∞ (fun z : ℂ => 1 + z * star z) := contDiff_const.add (contDiff_id.mul contDiff_star_real)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp only [fun z => (projectorNorth_entry z).1]
    exact contDiff_real_div contDiff_const hD hden
  · simp only [fun z => (projectorNorth_entry z).2.2.1]
    exact contDiff_real_div contDiff_star_real hD hden
  · simp only [fun z => (projectorNorth_entry z).2.1]
    exact contDiff_real_div contDiff_id hD hden
  · simp only [fun z => (projectorNorth_entry z).2.2.2]
    exact contDiff_real_div (contDiff_id.mul contDiff_star_real) hD hden

theorem projectorSouth_entry_smooth (i j : Fin 2) :
    ContDiff ℝ ∞ (fun w => (projectorSouth w).val i j) := by
  have hden : ∀ w : ℂ, w * star w + 1 ≠ 0 := fun w => by rw [add_comm]; exact one_add_normSq_ne w
  have hD : ContDiff ℝ ∞ (fun w : ℂ => w * star w + 1) := (contDiff_id.mul contDiff_star_real).add contDiff_const
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp only [fun w => (projectorSouth_entry w).2.2.2]
    exact contDiff_real_div (contDiff_id.mul contDiff_star_real) hD hden
  · simp only [fun w => (projectorSouth_entry w).2.1]
    exact contDiff_real_div contDiff_id hD hden
  · simp only [fun w => (projectorSouth_entry w).2.2.1]
    exact contDiff_real_div contDiff_star_real hD hden
  · simp only [fun w => (projectorSouth_entry w).1]
    exact contDiff_real_div contDiff_const hD hden

end ProjectorSmooth

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section ProjectorCoordinates

theorem projectorEntry_contMDiff (i j : Fin 2) :
    letI := projectorRealAtlas.charts
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun P : RankOneProjector => P.val i j) := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  intro P
  rcases projector_covered P with ⟨b, hb⟩
  have hc := (contMDiffOn_of_mem_maximalAtlas (projectorChart_mem b)).contMDiffAt
    ((projectorChartFamily b).open_source.mem_nhds hb)
  cases b
  · have hg := (projectorSouth_entry_smooth i j).contMDiff
    refine ((hg _).comp P hc).congr_of_eventuallyEq ?_
    filter_upwards [(projectorChartFamily false).open_source.mem_nhds hb] with P' hP'
    show P'.val i j = (projectorSouth (P'.val 0 1 / P'.val 1 1)).val i j
    rw [projectorSouth_of_coord P' hP']
  · have hg := (projectorNorth_entry_smooth i j).contMDiff
    refine ((hg _).comp P hc).congr_of_eventuallyEq ?_
    filter_upwards [(projectorChartFamily true).open_source.mem_nhds hb] with P' hP'
    show P'.val i j = (projectorNorth (P'.val 1 0 / P'.val 0 0)).val i j
    rw [projectorNorth_of_coord P' hP']

theorem projector_chart_mfderiv_injective (b : Bool) (P : RankOneProjector)
    (hP : P ∈ (projectorChartFamily b).source) :
    letI := projectorRealAtlas.charts
    Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (projectorChartFamily b) P) := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  set c := projectorChartFamily b
  have h1 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c P :=
    ((contMDiffOn_of_mem_maximalAtlas (projectorChart_mem b)).contMDiffAt
      (c.open_source.mem_nhds hP)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm (c P) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (projectorChart_mem b)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hP))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp P h2 h1
  have hid : c.symm ∘ c =ᶠ[𝓝 P] id := by
    filter_upwards [c.open_source.mem_nhds hP] with P' hP'
    exact c.left_inv hP'
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  intro u v huv
  have hu := DFunLike.congr_fun hcomp u
  have hv := DFunLike.congr_fun hcomp v
  have h1 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm (c P)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c P u) =
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm (c P)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c P v) := by rw [huv]
  exact hu.trans (h1.trans hv.symm)

theorem mfderiv_ratio_zero_aux (ea eb : RankOneProjector → ℂ) (P : RankOneProjector)
    (hb : eb P ≠ 0) (v : ℂ)
    (hea : letI := projectorRealAtlas.charts; MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ea P)
    (heb : letI := projectorRealAtlas.charts; MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) eb P)
    (ha0 : letI := projectorRealAtlas.charts; mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ea P v = 0)
    (hb0 : letI := projectorRealAtlas.charts; mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) eb P v = 0) :
    letI := projectorRealAtlas.charts
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun Q => ea Q / eb Q) P v = 0 := by
  letI := projectorRealAtlas.charts
  let D : ℂ →L[ℝ] ℂ := fderiv ℝ (fun z : ℂ => z⁻¹) (eb P)
  have hinv : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : ℂ => z⁻¹) (eb P) D :=
    (((differentiableAt_inv (𝕜 := ℂ) hb).restrictScalars ℝ).hasFDerivAt).hasMFDerivAt
  have hq := hinv.comp P heb.hasMFDerivAt
  have hpq := hea.hasMFDerivAt.mul hq
  have hfun : (fun Q => ea Q / eb Q) = ea * ((fun z : ℂ => z⁻¹) ∘ eb) :=
    funext fun Q => div_eq_mul_inv _ _
  rw [hfun]
  let M1 : ℂ →L[ℝ] ℂ := by exact mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ea P
  let M2 : ℂ →L[ℝ] ℂ := by exact mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) eb P
  let L : ℂ →L[ℝ] ℂ := ea P • (D.comp M2) + ((eb P)⁻¹) • M1
  have hL : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (ea * ((fun z : ℂ => z⁻¹) ∘ eb)) P L := by exact hpq
  have hM1 : M1 v = 0 := ha0
  have hM2 : M2 v = 0 := hb0
  have hLv : L v = 0 := by
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, hM1, hM2, map_zero, smul_zero, add_zero]
  exact (DFunLike.congr_fun hL.mfderiv v).trans hLv

theorem mfderiv_ratio_zero (a b : Fin 2 × Fin 2) (P : RankOneProjector) (hb : P.val b.1 b.2 ≠ 0)
    (v : ℂ) :
    letI := projectorRealAtlas.charts
    (∀ i j : Fin 2, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun Q : RankOneProjector => Q.val i j) P v = 0) →
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun Q : RankOneProjector => Q.val a.1 a.2 / Q.val b.1 b.2) P v = 0 := by
  letI := projectorRealAtlas.charts
  intro h
  exact mfderiv_ratio_zero_aux (fun Q => Q.val a.1 a.2) (fun Q => Q.val b.1 b.2) P hb v
    (((projectorEntry_contMDiff a.1 a.2) P).mdifferentiableAt (by simp))
    (((projectorEntry_contMDiff b.1 b.2) P).mdifferentiableAt (by simp)) (h a.1 a.2) (h b.1 b.2)

end ProjectorCoordinates

theorem projectorAtlas_coordinates :
    letI := projectorRealAtlas.charts
    IsOpenEmbedding projectorNorth ∧ IsOpenEmbedding projectorSouth ∧
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectorNorth ∧
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectorSouth ∧
    range projectorNorth = {P | 0 < (P.val 0 0).re} ∧
    range projectorSouth = {P | 0 < (P.val 1 1).re} ∧
    (range projectorNorth ∪ range projectorSouth = univ) ∧
    (∀ i j : Fin 2, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun P : RankOneProjector => P.val i j)) ∧
    (∀ (P : RankOneProjector) (v : ℂ), (∀ i j : Fin 2,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun Q : RankOneProjector => Q.val i j) P v = 0) → v = 0) := by
  letI := projectorRealAtlas.charts
  have hrN : range projectorNorth = {P | 0 < (P.val 0 0).re} := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      show 0 < ((projectorNorth z).val 0 0).re
      rw [(projectorNorth_entry z).1]; exact re_one_div_pos z
    · intro hP; exact ⟨_, projectorNorth_of_coord P hP⟩
  have hrS : range projectorSouth = {P | 0 < (P.val 1 1).re} := by
    ext P
    constructor
    · rintro ⟨w, rfl⟩
      show 0 < ((projectorSouth w).val 1 1).re
      rw [(projectorSouth_entry w).1, add_comm]; exact re_one_div_pos w
    · intro hP; exact ⟨_, projectorSouth_of_coord P hP⟩
  refine ⟨projectorNorthChart.symm.to_isOpenEmbedding rfl,
    projectorSouthChart.symm.to_isOpenEmbedding rfl, projectorNorth_contMDiff,
    projectorSouth_contMDiff, hrN, hrS, ?_, projectorEntry_contMDiff, ?_⟩
  · rw [hrN, hrS, eq_univ_iff_forall]
    exact projector_cover
  · intro P v h
    rcases projector_cover P with hP | hP
    · have h0 : P.val 0 0 ≠ 0 := fun h' => by rw [h'] at hP; simp at hP
      have hz := mfderiv_ratio_zero (1, 0) (0, 0) P h0 v h
      have hinj := projector_chart_mfderiv_injective true P hP
      exact hinj (hz.trans (map_zero _).symm)
    · have h1 : P.val 1 1 ≠ 0 := fun h' => by rw [h'] at hP; simp at hP
      have hz := mfderiv_ratio_zero (0, 1) (1, 1) P h1 v h
      have hinj := projector_chart_mfderiv_injective false P hP
      exact hinj (hz.trans (map_zero _).symm)

section ProjectorDiffeo

theorem projectiveSouth_real_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectiveSouth := fun z =>
  contMDiffAt_real_of_complex (n := ⊤)
    ((projectiveLineCharts_standard.2.2.1.of_le (by exact_mod_cast le_top)) z)

theorem projectiveNorth_real_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectiveNorth := fun z =>
  contMDiffAt_real_of_complex (n := ⊤)
    ((projectiveLineCharts_standard.1.of_le (by exact_mod_cast le_top)) z)

theorem lineChart_real_smooth (c : OpenPartialHomeomorph Line ℂ) (hc : c ∈ atlas ℂ Line)
    (l : Line) (hl : l ∈ c.source) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c l :=
  contMDiffAt_real_of_complex (n := ⊤)
    (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) (n := ∞)
      (IsManifold.subset_maximalAtlas hc)).contMDiffAt (c.open_source.mem_nhds hl)))

theorem projectorLine_smooth : letI := projectorRealAtlas.charts
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ projectorLine := by
  letI := projectorRealAtlas.charts
  haveI := projectorRealAtlas.smooth
  intro P
  rcases projector_covered P with ⟨b, hb⟩
  have hc := (contMDiffOn_of_mem_maximalAtlas (projectorChart_mem b)).contMDiffAt
    ((projectorChartFamily b).open_source.mem_nhds hb)
  cases b
  · refine ((projectiveNorth_real_smooth _).comp P hc).congr_of_eventuallyEq ?_
    filter_upwards [(projectorChartFamily false).open_source.mem_nhds hb] with Q hQ
    exact (projectorLine_coordinates Q).2.2 hQ
  · refine ((projectiveSouth_real_smooth _).comp P hc).congr_of_eventuallyEq ?_
    filter_upwards [(projectorChartFamily true).open_source.mem_nhds hb] with Q hQ
    exact (projectorLine_coordinates Q).2.1 hQ

theorem hermitianProjector_smooth : letI := projectorRealAtlas.charts
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ hermitianProjector := by
  letI := projectorRealAtlas.charts
  intro l
  have hS : southChart ∈ atlas ℂ Line := Or.inr rfl
  have hN : northChart ∈ atlas ℂ Line := Or.inl rfl
  rcases mem_southChart_or_northChart l with h | h
  · refine ((projectorNorth_contMDiff _).comp l (lineChart_real_smooth southChart hS l h)).congr_of_eventuallyEq ?_
    filter_upwards [southChart.open_source.mem_nhds h] with l' hl'
    show hermitianProjector l' = hermitianProjector (projectiveSouth (southChart l'))
    rw [southChart_south_of_mem (by rw [← southChart_source]; exact hl')]
  · refine ((projectorSouth_contMDiff _).comp l (lineChart_real_smooth northChart hN l h)).congr_of_eventuallyEq ?_
    filter_upwards [northChart.open_source.mem_nhds h] with l' hl'
    show hermitianProjector l' = hermitianProjector (projectiveNorth (northChart l'))
    rw [northChart_north_of_mem (by rw [← northChart_source]; exact hl')]

/-- The projective line is diffeomorphic to the rank-one projectors. -/
def projectorDiffeomorph : letI := projectorRealAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Line RankOneProjector ∞ //
      (∀ l, e l = hermitianProjector l) ∧ ∀ P, e.symm P = projectorLine P} :=
  letI := projectorRealAtlas.charts
  ⟨{ toFun := hermitianProjector
     invFun := projectorLine
     left_inv := projectorLine_hermitianProjector
     right_inv := hermitianProjector_projectorLine
     contMDiff_toFun := hermitianProjector_smooth
     contMDiff_invFun := projectorLine_smooth }, fun _ => rfl, fun _ => rfl⟩

end ProjectorDiffeo

section RealTransport

variable {E M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace N] [Nonempty E]

theorem real_contMDiffAt_of_chartRep {N' : Type} [TopologicalSpace N'] [ChartedSpace E N']
    {f : M → N'} {x : M} (hf : ContinuousAt f x)
    (h : (chartAt E (f x) ∘ f ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hf, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.toFun_eq_coe, range_id, Function.comp_id, Function.id_comp,
    OpenPartialHomeomorph.coe_coe_symm, OpenPartialHomeomorph.coe_coe, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm]
  exact (contDiffAt_id.congr_of_eventuallyEq h).contDiffWithinAt

/-- A homeomorphism onto a space with the transported structure is smooth both ways. -/
theorem transport_real_smooth (h : M ≃ₜ N) :
    letI := ManifoldAtlasTransport.chartedSpace (H := E) h
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.symm := by
  let _i := ManifoldAtlasTransport.chartedSpace (H := E) h
  refine ⟨fun x => real_contMDiffAt_of_chartRep h.continuous.continuousAt ?_,
    fun y => real_contMDiffAt_of_chartRep h.symm.continuous.continuousAt ?_⟩
  · filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show (chartAt E (h.symm (h x))).lift_openEmbedding h.isOpenEmbedding
      (h ((chartAt E x).symm z)) = z
    rw [ComplexManifold.lift_homeomorph_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      (chartAt E x).right_inv hz]
  · have hpt : chartAt E y y = chartAt E (h.symm y) (h.symm y) :=
      ComplexManifold.lift_homeomorph_apply (chartAt E (h.symm y)) h y
    rw [hpt]
    filter_upwards [(chartAt E (h.symm y)).open_target.mem_nhds
      (mem_chart_target E (h.symm y))] with z hz
    show chartAt E (h.symm y) (h.symm (h ((chartAt E (h.symm y)).symm z))) = z
    rw [Homeomorph.symm_apply_apply, (chartAt E (h.symm y)).right_inv hz]

end RealTransport

/-- Matrices of the node with a rank-one projector fixing them. -/
abbrev HermitianIncidence := {x : Node × RankOneProjector // x.2.val * x.1.val = x.1.val}

section HermitianIncidenceSection

theorem continuous_projectorLine : Continuous projectorLine := by
  letI := projectorRealAtlas.charts
  exact projectorLine_smooth.continuous

/-- The incidence variety with the projector of the line. -/
def hermitianHomeo : ColumnIncidence ≃ₜ HermitianIncidence where
  toFun x := ⟨(x.val.1, hermitianProjector x.val.2), (hermitianIncidence_iff _ _).1 x.property⟩
  invFun y := ⟨(y.val.1, projectorLine y.val.2), (hermitianIncidence_iff _ _).2 (by
    have : lineProjector (projectorLine y.val.2) = y.val.2.val :=
      congrArg Subtype.val (hermitianProjector_projectorLine y.val.2)
    rw [this]; exact y.property)⟩
  left_inv x := Subtype.ext (Prod.ext rfl (projectorLine_hermitianProjector x.val.2))
  right_inv y := Subtype.ext (Prod.ext rfl (hermitianProjector_projectorLine y.val.2))
  continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_hermitianProjector.comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_projectorLine.comp (continuous_snd.comp continuous_subtype_val))) _

end HermitianIncidenceSection

/-- The smooth real structure of the Hermitian incidence variety. -/
def hermitianIncidenceAtlas : RealAtlas (Fin 3 → ℂ) HermitianIncidence :=
  ⟨by letI := columnAtlas.charts; exact ManifoldAtlasTransport.chartedSpace hermitianHomeo, by
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    have : IsManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ ColumnIncidence := isManifold_real_of_complex
    exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ hermitianHomeo⟩

/-- The first chart of the Hermitian incidence variety. -/
def hermitianNorth (x : Fin 3 → ℂ) : HermitianIncidence :=
  ⟨((columnNorth x).val.1,hermitianProjector (columnNorth x).val.2),
    (hermitianIncidence_iff _ _).1 (columnNorth x).property⟩

/-- The second chart of the Hermitian incidence variety. -/
def hermitianSouth (x : Fin 3 → ℂ) : HermitianIncidence :=
  ⟨((columnSouth x).val.1,hermitianProjector (columnSouth x).val.2),
    (hermitianIncidence_iff _ _).1 (columnSouth x).property⟩

theorem hermitianHomeo_smooth :
    letI := columnAtlas.charts
    letI := hermitianIncidenceAtlas.charts
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ∞ hermitianHomeo ∧
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ∞ hermitianHomeo.symm := by
  letI := columnAtlas.charts
  exact transport_real_smooth hermitianHomeo

theorem columnChart_real_smooth (φ : (Fin 3 → ℂ) → ColumnIncidence)
    (hφ : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts φ) :
    letI := columnAtlas.charts
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ∞ φ := by
  letI := columnAtlas.charts
  haveI := columnAtlas.manifold
  have h : ContMDiff 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) ∞ φ := contMDiff_infty_of_one hφ
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h x)

theorem hermitianIncidence_coordinates : letI := hermitianIncidenceAtlas.charts
    IsOpenEmbedding hermitianNorth ∧ IsOpenEmbedding hermitianSouth ∧
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ∞ hermitianNorth ∧
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ∞ hermitianSouth ∧
    range hermitianNorth = {x | 0 < (x.val.2.val 0 0).re} ∧
    range hermitianSouth = {x | 0 < (x.val.2.val 1 1).re} ∧
    range hermitianNorth ∪ range hermitianSouth = univ ∧
    (∀ x : Fin 3 → ℂ,
      let p := hermitianNorth x
      (![p.val.2.val 1 0 / p.val.2.val 0 0,p.val.1.val 0 0,p.val.1.val 0 1] : Fin 3 → ℂ) = x) ∧
    (∀ x : Fin 3 → ℂ,
      let p := hermitianSouth x
      (![p.val.2.val 0 1 / p.val.2.val 1 1,p.val.1.val 1 0,p.val.1.val 1 1] : Fin 3 → ℂ) = x) := by
  letI := columnAtlas.charts
  letI := hermitianIncidenceAtlas.charts
  have hN : hermitianNorth = hermitianHomeo ∘ columnNorth := rfl
  have hS : hermitianSouth = hermitianHomeo ∘ columnSouth := rfl
  have hcN : IsOpenEmbedding columnNorth :=
    columnHomeo.isOpenEmbedding.comp twoChartManifold.2.2.1
  have hcS : IsOpenEmbedding columnSouth :=
    columnHomeo.isOpenEmbedding.comp twoChartManifold.2.2.2.1
  have hrN : range hermitianNorth = {x | 0 < (x.val.2.val 0 0).re} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show 0 < ((projectorNorth (x 0)).val 0 0).re
      rw [(projectorNorth_entry _).1]; exact re_one_div_pos _
    · intro hy
      let q := hermitianHomeo.symm y
      have hq : q.val.2.rep 0 ≠ 0 := by
        have hl : q.val.2 = projectiveSouth (y.val.2.val 1 0 / y.val.2.val 0 0) :=
          (projectorLine_coordinates y.val.2).2.1 hy
        rw [hl]; exact rep_projectiveSouth_zero _
      refine ⟨![southChart q.val.2, q.val.1.val 0 0, q.val.1.val 0 1], ?_⟩
      rw [hN, comp_apply, columnNorth_inv q hq]
      exact hermitianHomeo.apply_symm_apply y
  have hrS : range hermitianSouth = {x | 0 < (x.val.2.val 1 1).re} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show 0 < ((projectorSouth (x 0)).val 1 1).re
      rw [(projectorSouth_entry _).1, add_comm]; exact re_one_div_pos _
    · intro hy
      let q := hermitianHomeo.symm y
      have hq : q.val.2.rep 1 ≠ 0 := by
        have hl : q.val.2 = projectiveNorth (y.val.2.val 0 1 / y.val.2.val 1 1) :=
          (projectorLine_coordinates y.val.2).2.2 hy
        rw [hl]; exact rep_projectiveNorth_one _
      refine ⟨![northChart q.val.2, q.val.1.val 1 0, q.val.1.val 1 1], ?_⟩
      rw [hS, comp_apply, columnSouth_inv q hq]
      exact hermitianHomeo.apply_symm_apply y
  refine ⟨?_, ?_, ?_, ?_, hrN, hrS, ?_, fun x => ?_, fun x => ?_⟩
  · rw [hN]; exact hermitianHomeo.isOpenEmbedding.comp hcN
  · rw [hS]; exact hermitianHomeo.isOpenEmbedding.comp hcS
  · rw [hN]; exact hermitianHomeo_smooth.1.comp (columnChart_real_smooth _ columnNorth_holomorphic)
  · rw [hS]; exact hermitianHomeo_smooth.1.comp (columnChart_real_smooth _ columnSouth_holomorphic)
  · rw [hrN, hrS, eq_univ_iff_forall]
    exact fun y => projector_cover y.val.2
  · show (![(projectorNorth (x 0)).val 1 0 / (projectorNorth (x 0)).val 0 0,
      (columnMatrix₀ x) 0 0, (columnMatrix₀ x) 0 1] : Fin 3 → ℂ) = x
    rw [projectorNorth_coord]
    funext m; fin_cases m <;> rfl
  · show (![(projectorSouth (x 0)).val 0 1 / (projectorSouth (x 0)).val 1 1,
      (columnMatrix₁ x) 1 0, (columnMatrix₁ x) 1 1] : Fin 3 → ℂ) = x
    rw [projectorSouth_coord]
    funext m; fin_cases m <;> rfl

/-- **The column resolution is diffeomorphic to the Hermitian incidence variety.** -/
def hermitianIncidenceDiffeomorph :
    letI := columnAtlas.charts
    letI := hermitianIncidenceAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,Fin 3 → ℂ) ColumnIncidence HermitianIncidence ∞ //
      (∀ x, (e x).val = (x.val.1,hermitianProjector x.val.2)) ∧
      ∀ x, (e.symm x).val = (x.val.1,projectorLine x.val.2)} :=
  letI := columnAtlas.charts
  letI := hermitianIncidenceAtlas.charts
  ⟨{ toEquiv := hermitianHomeo.toEquiv
     contMDiff_toFun := hermitianHomeo_smooth.1
     contMDiff_invFun := hermitianHomeo_smooth.2 }, fun _ => rfl, fun _ => rfl⟩

theorem hermitianProjectionSquare :
    (fun x : HermitianIncidence => x.val.1) ∘ hermitianIncidenceDiffeomorph.val = columnProjection := rfl

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

/-- The outer product `s lᵀ`. -/
def outer (s l : Fin 2 → ℂ) : Mat := fun i j => s i * l j

/-- The Hermitian length of a vector of `ℂ²`. -/
def hermitianNorm (s : Fin 2 → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (s i))

theorem hermitianNorm_sq (s : Fin 2 → ℂ) : hermitianNorm s ^ 2 = ∑ i, Complex.normSq (s i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem outer_frobeniusNorm (s l : Fin 2 → ℂ) : ‖outer s l‖ = hermitianNorm s * hermitianNorm l := by
  rw [Matrix.frobenius_norm_def, hermitianNorm, hermitianNorm, ← Real.sqrt_mul
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _), ← Real.sqrt_eq_rpow]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [outer, norm_mul, Real.rpow_two, mul_pow, Complex.sq_norm, Complex.sq_norm]

/-- The Euclidean model space of dimension `n`. -/
abbrev RModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The quaternion `i`. -/
def qi : Quaternion ℝ := ⟨0,1,0,0⟩

/-- The quaternion `j`. -/
def qj : Quaternion ℝ := ⟨0,0,1,0⟩

/-- `s ↦ s₀ + j s₁`. -/
def leftQuaternion (s : Fin 2 → ℂ) : Quaternion ℝ := Quaternion.ofComplex (s 0) + qj * Quaternion.ofComplex (s 1)

/-- `l ↦ l₀ + l₁ j`. -/
def rightQuaternion (s : Fin 2 → ℂ) : Quaternion ℝ := Quaternion.ofComplex (s 0) + Quaternion.ofComplex (s 1) * qj

/-- Imaginary unit quaternions. -/
abbrev ImaginaryUnit := {x : Quaternion ℝ // x.re = 0 ∧ ‖x‖ = 1}

/-- Unit quaternions. -/
abbrev QuaternionUnit := {x : Quaternion ℝ // ‖x‖ = 1}

section Spheres

theorem quaternion_norm_sq (x : Quaternion ℝ) :
    ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem euclid3_norm_sq (a b c : ℝ) : ‖(!₂[a, b, c] : RModel 3)‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

theorem euclid4_norm_sq (a b c d : ℝ) : ‖(!₂[a, b, c, d] : RModel 4)‖ ^ 2 = a^2 + b^2 + c^2 + d^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_four]

theorem norm_eq_one_iff_sq {x : ℝ} (hx : 0 ≤ x) : x = 1 ↔ x ^ 2 = 1 := by
  constructor
  · rintro rfl; norm_num
  · intro h; nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

/-- Imaginary unit quaternions as the unit sphere of `ℝ³`. -/
def sphereTwoCoordinateHomeomorph : ImaginaryUnit ≃ₜ Metric.sphere (0 : RModel 3) 1 where
  toFun x := ⟨!₂[x.val.imI,x.val.imJ,x.val.imK], by
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_sq (norm_nonneg _), euclid3_norm_sq]
    have h := quaternion_norm_sq x.val
    rw [x.property.2, x.property.1] at h
    linarith⟩
  invFun v := ⟨Quaternion.linearIsometryEquivTuple.symm !₂[0, v.val 0, v.val 1, v.val 2], rfl, by
    rw [LinearIsometryEquiv.norm_map, norm_eq_one_iff_sq (norm_nonneg _), euclid4_norm_sq]
    have hv := v.property
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_sq (norm_nonneg _), EuclideanSpace.norm_eq,
      Real.sq_sqrt (by positivity)] at hv
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hv
    linarith⟩
  left_inv x := by
    apply Subtype.ext
    ext <;> simp [x.property.1]
  right_inv v := by
    apply Subtype.ext
    ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Quaternion.continuous_imI.comp continuous_subtype_val
    · exact Quaternion.continuous_imJ.comp continuous_subtype_val
    · exact Quaternion.continuous_imK.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ i : Fin 3, Continuous fun v : Metric.sphere (0 : RModel 3) 1 => v.val i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have : Continuous fun v : Metric.sphere (0 : RModel 3) 1 => (!₂[0, v.val 0, v.val 1, v.val 2] : RModel 4) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact h 0
      · exact h 1
      · exact h 2
    exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp this

/-- Unit quaternions as the unit sphere of `ℝ⁴`. -/
def sphereThreeCoordinateHomeomorph : QuaternionUnit ≃ₜ Metric.sphere (0 : RModel 4) 1 where
  toFun x := ⟨!₂[x.val.re,x.val.imI,x.val.imJ,x.val.imK], by
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff_sq (norm_nonneg _), euclid4_norm_sq]
    have h := quaternion_norm_sq x.val
    rw [x.property] at h
    linarith⟩
  invFun v := ⟨Quaternion.linearIsometryEquivTuple.symm v.val, by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 v.property⟩
  left_inv x := by
    apply Subtype.ext
    ext <;> rfl
  right_inv v := by
    apply Subtype.ext
    ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val

end Spheres

/-- The smooth structure of the imaginary unit quaternions, from the sphere. -/
def imaginaryUnitAtlas : RealAtlas (RModel 2) ImaginaryUnit :=
  ⟨ManifoldAtlasTransport.chartedSpace sphereTwoCoordinateHomeomorph.symm,
    ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 2) ∞ sphereTwoCoordinateHomeomorph.symm⟩

/-- The smooth structure of the unit quaternions, from the sphere. -/
def quaternionUnitAtlas : RealAtlas (RModel 3) QuaternionUnit :=
  ⟨ManifoldAtlasTransport.chartedSpace sphereThreeCoordinateHomeomorph.symm,
    ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 3) ∞ sphereThreeCoordinateHomeomorph.symm⟩

/-- The product structure on `S² × S³`. -/
def sphereProductAtlas : RealAtlas (RModel 2 × RModel 3) (ImaginaryUnit × QuaternionUnit) :=
  letI := imaginaryUnitAtlas.charts
  letI := quaternionUnitAtlas.charts
  ⟨prodChartedSpace (RModel 2) ImaginaryUnit (RModel 3) QuaternionUnit,by
    have := imaginaryUnitAtlas.smooth
    have := quaternionUnitAtlas.smooth
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, RModel 2)) (I' := 𝓘(ℝ, RModel 3)) ImaginaryUnit QuaternionUnit⟩

theorem quaternionSphereAtlases_spec :
    letI := imaginaryUnitAtlas.charts
    letI := quaternionUnitAtlas.charts
    (∀ x, (sphereTwoCoordinateHomeomorph x).val = !₂[x.val.imI,x.val.imJ,x.val.imK]) ∧
    (∀ x, (sphereThreeCoordinateHomeomorph x).val = !₂[x.val.re,x.val.imI,x.val.imJ,x.val.imK]) ∧
    ContMDiff 𝓘(ℝ,RModel 2) 𝓘(ℝ,RModel 2) ∞ sphereTwoCoordinateHomeomorph ∧
    ContMDiff 𝓘(ℝ,RModel 2) 𝓘(ℝ,RModel 2) ∞ sphereTwoCoordinateHomeomorph.symm ∧
    ContMDiff 𝓘(ℝ,RModel 3) 𝓘(ℝ,RModel 3) ∞ sphereThreeCoordinateHomeomorph ∧
    ContMDiff 𝓘(ℝ,RModel 3) 𝓘(ℝ,RModel 3) ∞ sphereThreeCoordinateHomeomorph.symm := by
  have h2 := transport_real_smooth (E := RModel 2) sphereTwoCoordinateHomeomorph.symm
  have h3 := transport_real_smooth (E := RModel 3) sphereThreeCoordinateHomeomorph.symm
  exact ⟨fun _ => rfl, fun _ => rfl, h2.2, h2.1, h3.2, h3.1⟩

section RealModelChange
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- The real structure obtained by changing the model along `L : E ≃L[ℝ] F`. -/
@[instance_reducible]
def realModelChange (L : E ≃L[ℝ] F) : ChartedSpace F M where
  atlas := (fun e : OpenPartialHomeomorph M E => e.trans L.toHomeomorph.toOpenPartialHomeomorph) ''
    atlas E M
  chartAt x := (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

theorem realModelChange_isManifold [IsManifold 𝓘(ℝ, E) ∞ M] (L : E ≃L[ℝ] F) :
    letI := realModelChange (M := M) L
    IsManifold 𝓘(ℝ, F) ∞ M := by
  let _i := realModelChange (M := M) L
  refine isManifold_of_contDiffOn 𝓘(ℝ, F) ∞ M ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hc : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
    have h := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    simpa [contDiffPregroupoid, OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source]
      using h.1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ]
  have key : ContDiffOn ℝ ∞ (L ∘ (e' ∘ e.symm) ∘ L.symm)
      (L.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source)) :=
    L.contDiff.comp_contDiffOn (hc.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine key.congr_mono (fun z _ => rfl) ?_
  intro z hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage,
    Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
    mem_univ, true_and, and_true, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hz
  exact hz

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

/-- Smoothness into a manifold does not see a change of model. -/
theorem realModelChange_target_iff (L : E ≃L[ℝ] F) {f : X → M} {x : X} :
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ f x ↔
    @ContMDiffAt ℝ _ G _ _ G _ 𝓘(ℝ, G) X _ _ F _ _ F _ 𝓘(ℝ, F) M _ (realModelChange L) ∞ f x := by
  rw [contMDiffAt_iff,
    @contMDiffAt_iff ℝ _ G _ _ G _ 𝓘(ℝ, G) X _ _ F _ _ F _ 𝓘(ℝ, F) M _ (realModelChange L)]
  refine and_congr Iff.rfl ⟨fun h => L.contDiff.contDiffAt.comp_contDiffWithinAt _ h, fun h => ?_⟩
  have h' : ContDiffWithinAt ℝ ∞ (L.symm ∘ (L ∘ (extChartAt 𝓘(ℝ, E) (f x) ∘ f ∘
      (extChartAt 𝓘(ℝ, G) x).symm))) (range 𝓘(ℝ, G)) (extChartAt 𝓘(ℝ, G) x x) :=
    L.symm.contDiff.contDiffAt.comp_contDiffWithinAt _ h
  simpa [Function.comp_def] using h'

/-- Smoothness out of a manifold does not see a change of model. -/
theorem realModelChange_source_iff (L : E ≃L[ℝ] F) {f : M → X} {x : M} :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ f x ↔
    @ContMDiffAt ℝ _ F _ _ F _ 𝓘(ℝ, F) M _ (realModelChange L) G _ _ G _ 𝓘(ℝ, G) X _ _ ∞ f x := by
  rw [contMDiffAt_iff,
    @contMDiffAt_iff ℝ _ F _ _ F _ 𝓘(ℝ, F) M _ (realModelChange L) G _ _ G _ 𝓘(ℝ, G) X _ _]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : ContDiffAt ℝ ∞ ((extChartAt 𝓘(ℝ, G) (f x) ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm) ∘ L.symm)
        (L (extChartAt 𝓘(ℝ, E) x x)) := by
      refine ContDiffAt.comp _ ?_ L.symm.contDiff.contDiffAt
      rw [L.symm_apply_apply]
      exact h.contDiffAt (by simp)
    exact h3.contDiffWithinAt
  · have h0 : ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, G) (f x) ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm ∘ L.symm)
        (L (extChartAt 𝓘(ℝ, E) x x)) := h.contDiffAt (by simp)
    have h3 := h0.comp (extChartAt 𝓘(ℝ, E) x x) L.contDiff.contDiffAt
    simpa [Function.comp_def] using h3.contDiffWithinAt (s := range 𝓘(ℝ, E))

end RealModelChange

section IntoOpen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

/-- A map into an open subset is smooth exactly when its composite with the inclusion is. -/
theorem real_contMDiffAt_into_open {U : TopologicalSpace.Opens M} {f : X → U} {x : X} :
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ f x ↔ ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ (fun z => (f z : M)) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, Topology.IsInducing.subtypeVal.continuousAt_iff]
  rfl

end IntoOpen

section QuaternionAlgebra

open Quaternion

attribute [local simp] Quaternion.re_mul Quaternion.imI_mul Quaternion.imJ_mul Quaternion.imK_mul

@[simp] theorem qi_re : qi.re = 0 := rfl
@[simp] theorem qi_imI : qi.imI = 1 := rfl
@[simp] theorem qi_imJ : qi.imJ = 0 := rfl
@[simp] theorem qi_imK : qi.imK = 0 := rfl
@[simp] theorem qj_re : qj.re = 0 := rfl
@[simp] theorem qj_imI : qj.imI = 0 := rfl
@[simp] theorem qj_imJ : qj.imJ = 1 := rfl
@[simp] theorem qj_imK : qj.imK = 0 := rfl

theorem qi_eq : qi = ((Complex.I : ℂ) : Quaternion ℝ) := by
  ext <;> simp

theorem qi_mul_qi : qi * qi = -1 := by
  ext <;> simp

theorem qj_mul_qj : qj * qj = -1 := by
  ext <;> simp

theorem norm_qi : ‖qi‖ = 1 := by
  rw [norm_eq_one_iff_sq (norm_nonneg _), quaternion_norm_sq]; simp

theorem norm_qj : ‖qj‖ = 1 := by
  rw [norm_eq_one_iff_sq (norm_nonneg _), quaternion_norm_sq]; simp

theorem leftQuaternion_comps (s : Fin 2 → ℂ) :
    (leftQuaternion s).re = (s 0).re ∧ (leftQuaternion s).imI = (s 0).im ∧
    (leftQuaternion s).imJ = (s 1).re ∧ (leftQuaternion s).imK = -(s 1).im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [leftQuaternion]

theorem rightQuaternion_comps (s : Fin 2 → ℂ) :
    (rightQuaternion s).re = (s 0).re ∧ (rightQuaternion s).imI = (s 0).im ∧
    (rightQuaternion s).imJ = (s 1).re ∧ (rightQuaternion s).imK = (s 1).im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rightQuaternion]

theorem leftQuaternion_injective : Injective leftQuaternion := by
  intro s s' h
  obtain ⟨a1, a2, a3, a4⟩ := leftQuaternion_comps s
  obtain ⟨b1, b2, b3, b4⟩ := leftQuaternion_comps s'
  have h1 := congrArg (·.re) h
  have h2 := congrArg (·.imI) h
  have h3 := congrArg (·.imJ) h
  have h4 := congrArg (·.imK) h
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact Complex.ext (by linarith) (by linarith)
  · exact Complex.ext (by linarith) (by linarith)

theorem rightQuaternion_injective : Injective rightQuaternion := by
  intro s s' h
  obtain ⟨a1, a2, a3, a4⟩ := rightQuaternion_comps s
  obtain ⟨b1, b2, b3, b4⟩ := rightQuaternion_comps s'
  have h1 := congrArg (·.re) h
  have h2 := congrArg (·.imI) h
  have h3 := congrArg (·.imJ) h
  have h4 := congrArg (·.imK) h
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact Complex.ext (by linarith) (by linarith)
  · exact Complex.ext (by linarith) (by linarith)

theorem leftQuaternion_smul (c : ℂ) (s : Fin 2 → ℂ) :
    leftQuaternion (c • s) = leftQuaternion s * (c : Quaternion ℝ) := by
  ext <;> simp [leftQuaternion] <;> ring

theorem rightQuaternion_smul (c : ℂ) (s : Fin 2 → ℂ) :
    rightQuaternion (c • s) = (c : Quaternion ℝ) * rightQuaternion s := by
  ext <;> simp [rightQuaternion]

theorem hermitianNorm_sq' (s : Fin 2 → ℂ) :
    hermitianNorm s ^ 2 = (s 0).re ^ 2 + (s 0).im ^ 2 + (s 1).re ^ 2 + (s 1).im ^ 2 := by
  rw [hermitianNorm_sq, Fin.sum_univ_two, Complex.normSq_apply, Complex.normSq_apply]; ring

theorem hermitianNorm_nonneg (s : Fin 2 → ℂ) : 0 ≤ hermitianNorm s := Real.sqrt_nonneg _

theorem norm_leftQuaternion (s : Fin 2 → ℂ) : ‖leftQuaternion s‖ = hermitianNorm s := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (hermitianNorm_nonneg _), quaternion_norm_sq, hermitianNorm_sq']
  obtain ⟨a1, a2, a3, a4⟩ := leftQuaternion_comps s
  rw [a1, a2, a3, a4]; ring

theorem norm_rightQuaternion (s : Fin 2 → ℂ) : ‖rightQuaternion s‖ = hermitianNorm s := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (hermitianNorm_nonneg _), quaternion_norm_sq, hermitianNorm_sq']
  obtain ⟨a1, a2, a3, a4⟩ := rightQuaternion_comps s
  rw [a1, a2, a3, a4]

theorem hermitianNorm_smul (c : ℂ) (s : Fin 2 → ℂ) : hermitianNorm (c • s) = ‖c‖ * hermitianNorm s := by
  rw [← norm_rightQuaternion, rightQuaternion_smul, norm_mul, norm_rightQuaternion]
  congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quaternion_norm_sq, Complex.sq_norm,
    Complex.normSq_apply]
  simp; ring

theorem commute_qi {t : Quaternion ℝ} (h : t * qi = qi * t) :
    t = ((⟨t.re, t.imI⟩ : ℂ) : Quaternion ℝ) := by
  have hJ := congrArg (·.imJ) h
  have hK := congrArg (·.imK) h
  simp at hJ hK
  ext <;> simp <;> linarith

theorem re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp; ring

theorem re_conj (u x : Quaternion ℝ) (hu : u ≠ 0) : (u * x * u⁻¹).re = x.re := by
  rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem norm_conj (u x : Quaternion ℝ) (hu : u ≠ 0) : ‖u * x * u⁻¹‖ = ‖x‖ := by
  rw [norm_mul, norm_mul, norm_inv, mul_comm ‖u‖, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu),
    mul_one]

theorem coeComplex_commute (a b : ℂ) : (a : Quaternion ℝ) * b = b * a := by
  rw [← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]

theorem coeComplex_inv (c : ℂ) : ((c⁻¹ : ℂ) : Quaternion ℝ) = (c : Quaternion ℝ)⁻¹ :=
  map_inv₀ Quaternion.ofComplex c

theorem norm_coeComplex (c : ℂ) : ‖(c : Quaternion ℝ)‖ = ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quaternion_norm_sq, Complex.sq_norm,
    Complex.normSq_apply]
  simp; ring

end QuaternionAlgebra

section HopfLink

open Quaternion

attribute [local simp] Quaternion.re_mul Quaternion.imI_mul Quaternion.imJ_mul Quaternion.imK_mul

/-- Unit vectors of `ℂ²`. -/
abbrev UnitVector := {s : Fin 2 → ℂ // hermitianNorm s = 1}

theorem unit_ne_zero {u : Quaternion ℝ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl; simp at hu

/-- Pairs of unit vectors up to the circle acting with opposite weights. -/
def oppositeWeightSetoid : Setoid (UnitVector × UnitVector) where
  r p q := ∃ t : ℂ, ‖t‖ = 1 ∧ q.1.val = t • p.1.val ∧ q.2.val = t⁻¹ • p.2.val
  iseqv := by
    refine ⟨fun p => ⟨1, by simp, by simp, by simp⟩, ?_, ?_⟩
    · rintro p q ⟨t, ht, h1, h2⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      refine ⟨t⁻¹, by simp [ht], ?_, ?_⟩
      · rw [h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      · rw [h2, smul_smul, inv_inv, mul_inv_cancel₀ ht0, one_smul]
    · rintro p q r ⟨t, ht, h1, h2⟩ ⟨t', ht', h1', h2'⟩
      refine ⟨t' * t, by simp [ht, ht'], ?_, ?_⟩
      · rw [h1', h1, smul_smul]
      · rw [h2', h2, smul_smul, mul_inv, mul_comm t'⁻¹]

/-- The quotient `(S³ × S³)/S¹`. -/
abbrev SpinorQuotient := Quotient oppositeWeightSetoid

theorem leftQuaternion_unit (s : UnitVector) : ‖leftQuaternion s.val‖ = 1 := by
  rw [norm_leftQuaternion, s.property]

theorem rightQuaternion_unit (s : UnitVector) : ‖rightQuaternion s.val‖ = 1 := by
  rw [norm_rightQuaternion, s.property]

/-- The conjugate of `i` by a unit quaternion, as an imaginary unit. -/
def conjQi (u : Quaternion ℝ) (hu : ‖u‖ = 1) : ImaginaryUnit :=
  ⟨u * qi * u⁻¹, by rw [re_conj _ _ (unit_ne_zero hu)]; rfl, by
    rw [norm_conj _ _ (unit_ne_zero hu), norm_qi]⟩

/-- The pair `(u i u⁻¹, u v)` of a pair of unit vectors. -/
def linkMap (p : UnitVector × UnitVector) : ImaginaryUnit × QuaternionUnit :=
  (conjQi (leftQuaternion p.1.val) (leftQuaternion_unit p.1),
    ⟨leftQuaternion p.1.val * rightQuaternion p.2.val, by
      rw [norm_mul, leftQuaternion_unit, rightQuaternion_unit, one_mul]⟩)

theorem linkMap_respects (p q : UnitVector × UnitVector) (h : oppositeWeightSetoid p q) :
    linkMap p = linkMap q := by
  obtain ⟨t, ht, h1, h2⟩ := h
  have ht0 : (t : Quaternion ℝ) ≠ 0 := by
    intro h0; rw [← norm_eq_zero, norm_coeComplex, ht] at h0; exact one_ne_zero h0
  have hu : leftQuaternion q.1.val = leftQuaternion p.1.val * t := by
    rw [h1, leftQuaternion_smul]
  have hv : rightQuaternion q.2.val = (t : Quaternion ℝ)⁻¹ * rightQuaternion p.2.val := by
    rw [h2, rightQuaternion_smul, coeComplex_inv]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show leftQuaternion p.1.val * qi * (leftQuaternion p.1.val)⁻¹ =
      leftQuaternion q.1.val * qi * (leftQuaternion q.1.val)⁻¹
    rw [hu, mul_inv_rev, qi_eq]
    have hc : (t : Quaternion ℝ) * (Complex.I : Quaternion ℝ) = (Complex.I : Quaternion ℝ) * t :=
      coeComplex_commute _ _
    calc leftQuaternion p.1.val * ↑Complex.I * (leftQuaternion p.1.val)⁻¹
        = leftQuaternion p.1.val * (↑Complex.I * (↑t * (↑t)⁻¹)) * (leftQuaternion p.1.val)⁻¹ := by
          rw [mul_inv_cancel₀ ht0, mul_one]
      _ = leftQuaternion p.1.val * ↑t * ↑Complex.I * ((↑t)⁻¹ * (leftQuaternion p.1.val)⁻¹) := by
          rw [← mul_assoc (Complex.I : Quaternion ℝ), ← hc]; simp only [mul_assoc]
  · show leftQuaternion p.1.val * rightQuaternion p.2.val =
      leftQuaternion q.1.val * rightQuaternion q.2.val
    rw [hu, hv, mul_assoc, ← mul_assoc (t : Quaternion ℝ), mul_inv_cancel₀ ht0, one_mul]

/-- The map `[s, l] ↦ (u i u⁻¹, u v)` with `u = s₀ + j s₁` and `v = l₀ + l₁ j`. -/
def quaternionLink (h : SpinorQuotient) : ImaginaryUnit × QuaternionUnit :=
  Quotient.lift linkMap linkMap_respects h

theorem quaternionLink_mk (p : UnitVector × UnitVector) :
    quaternionLink (Quotient.mk oppositeWeightSetoid p) = linkMap p := rfl

theorem quaternionLink_injective : Injective quaternionLink := by
  intro a b hab
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  rw [quaternionLink_mk, quaternionLink_mk] at hab
  apply Quotient.sound
  set u := leftQuaternion p.1.val
  set u' := leftQuaternion q.1.val
  have hu0 : u ≠ 0 := unit_ne_zero (leftQuaternion_unit p.1)
  have hu0' : u' ≠ 0 := unit_ne_zero (leftQuaternion_unit q.1)
  have e1 : u * qi * u⁻¹ = u' * qi * u'⁻¹ := congrArg (fun y => y.1.val) hab
  have e2 : u * rightQuaternion p.2.val = u' * rightQuaternion q.2.val :=
    congrArg (fun y => y.2.val) hab
  set t := u⁻¹ * u'
  have hcomm : t * qi = qi * t := by
    have : u⁻¹ * (u * qi * u⁻¹) * u' = u⁻¹ * (u' * qi * u'⁻¹) * u' := by rw [e1]
    simp only [mul_assoc, inv_mul_cancel_left₀ hu0, inv_mul_cancel₀ hu0', mul_one] at this
    simp only [t, mul_assoc]
    exact this.symm
  set c : ℂ := ⟨t.re, t.imI⟩
  have htc : t = c := commute_qi hcomm
  have hnt : ‖t‖ = 1 := by
    rw [norm_mul, norm_inv, leftQuaternion_unit, leftQuaternion_unit, inv_one, one_mul]
  have hc : ‖c‖ = 1 := by rw [← norm_coeComplex, ← htc, hnt]
  have hc0 : (c : Quaternion ℝ) ≠ 0 := by rw [← htc]; exact unit_ne_zero hnt
  have hu' : u' = u * c := by rw [← htc]; simp only [t, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  refine ⟨c, hc, leftQuaternion_injective ?_, rightQuaternion_injective ?_⟩
  · rw [leftQuaternion_smul]; exact hu'
  · rw [rightQuaternion_smul, coeComplex_inv]
    rw [hu', mul_assoc] at e2
    have := congrArg (fun y => (c : Quaternion ℝ)⁻¹ * (u⁻¹ * y)) e2
    simp only [← mul_assoc, inv_mul_cancel₀ hu0, one_mul, inv_mul_cancel₀ hc0] at this
    exact this.symm

/-- The normalized lift `(1 - x i)/|1 - x i|`. -/
def hopfLiftPlus (x : Quaternion ℝ) : Quaternion ℝ := (‖1-x*qi‖⁻¹ : ℝ) • (1-x*qi)

/-- The lift `j · hopfLiftPlus (j⁻¹ x j)`. -/
def hopfLiftMinus (x : Quaternion ℝ) : Quaternion ℝ := qj * hopfLiftPlus (qj⁻¹*x*qj)

/-- The pair of unit vectors of two unit quaternions. -/
def quaternionPair (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : UnitVector × UnitVector :=
  (⟨![⟨u.re,u.imI⟩,⟨u.imJ,-u.imK⟩],by
    have h := quaternion_norm_sq u
    rw [hu] at h
    rw [← sq_eq_sq₀ (hermitianNorm_nonneg _) zero_le_one, hermitianNorm_sq']
    simp; linarith⟩,⟨![⟨v.re,v.imI⟩,⟨v.imJ,v.imK⟩],by
    have h := quaternion_norm_sq v
    rw [hv] at h
    rw [← sq_eq_sq₀ (hermitianNorm_nonneg _) zero_le_one, hermitianNorm_sq']
    simp; linarith⟩)

theorem leftQuaternion_pair (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    leftQuaternion (quaternionPair u v hu hv).1.val = u := by
  ext <;> simp [leftQuaternion, quaternionPair]

theorem rightQuaternion_pair (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rightQuaternion (quaternionPair u v hu hv).2.val = v := by
  ext <;> simp [rightQuaternion, quaternionPair]

theorem imaginary_mul_self {x : Quaternion ℝ} (h0 : x.re = 0) (h1 : ‖x‖ = 1) : x * x = -1 := by
  have h := quaternion_norm_sq x
  rw [h1, h0] at h
  ext <;> simp [h0] <;> nlinarith

theorem qi_inv : qi⁻¹ = -qi := by
  rw [inv_eq_of_mul_eq_one_right]; rw [mul_neg, qi_mul_qi, neg_neg]

theorem qj_inv : qj⁻¹ = -qj := by
  rw [inv_eq_of_mul_eq_one_right]; rw [mul_neg, qj_mul_qj, neg_neg]

theorem one_sub_mul_qi_ne_zero {x : Quaternion ℝ} (hx : x ≠ -qi) : 1 - x * qi ≠ 0 := by
  intro h
  apply hx
  have : x * qi = 1 := (sub_eq_zero.1 h).symm
  rw [← qi_inv]; exact eq_inv_of_mul_eq_one_left this

theorem hopfLiftPlus_spec {x : Quaternion ℝ} (h0 : x.re = 0) (h1 : ‖x‖ = 1) (hx : x ≠ -qi) :
    ‖hopfLiftPlus x‖ = 1 ∧ hopfLiftPlus x * qi * (hopfLiftPlus x)⁻¹ = x := by
  have ha := one_sub_mul_qi_ne_zero hx
  have hn : ‖1 - x * qi‖ ≠ 0 := norm_ne_zero_iff.2 ha
  refine ⟨?_, ?_⟩
  · rw [hopfLiftPlus, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  · have hr : (‖1-x*qi‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero hn
    have key : (1 - x * qi) * qi = x * (1 - x * qi) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, qi_mul_qi, ← mul_assoc,
        imaginary_mul_self h0 h1]
      noncomm_ring
    have hr' : ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ) ≠ 0 := by
      intro h; exact hr (Quaternion.coe_injective h)
    have e : hopfLiftPlus x = ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ) * (1 - x * qi) :=
      (Quaternion.coe_mul_eq_smul _ _).symm
    have k2 : (1 - x * qi) * qi * (1 - x * qi)⁻¹ = x := by
      rw [key, mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [e, mul_inv_rev]
    calc ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ) * (1 - x * qi) * qi *
          ((1 - x * qi)⁻¹ * ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ)⁻¹)
        = ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ) * ((1 - x * qi) * qi * (1 - x * qi)⁻¹) *
          ((‖1-x*qi‖⁻¹ : ℝ) : Quaternion ℝ)⁻¹ := by simp only [mul_assoc]
      _ = x := by rw [k2, Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ hr', mul_one]

theorem conj_qj_imaginary {x : Quaternion ℝ} (h0 : x.re = 0) (h1 : ‖x‖ = 1) :
    (qj⁻¹ * x * qj).re = 0 ∧ ‖qj⁻¹ * x * qj‖ = 1 := by
  have hj : qj⁻¹ ≠ 0 := inv_ne_zero (unit_ne_zero norm_qj)
  have e : qj⁻¹ * x * qj = qj⁻¹ * x * qj⁻¹⁻¹ := by rw [inv_inv]
  rw [e, re_conj _ _ hj, norm_conj _ _ hj]
  exact ⟨h0, h1⟩

theorem hopfLiftMinus_spec {x : Quaternion ℝ} (h0 : x.re = 0) (h1 : ‖x‖ = 1) (hx : x ≠ qi) :
    ‖hopfLiftMinus x‖ = 1 ∧ hopfLiftMinus x * qi * (hopfLiftMinus x)⁻¹ = x := by
  obtain ⟨h0', h1'⟩ := conj_qj_imaginary h0 h1
  have hj0 : qj ≠ 0 := unit_ne_zero norm_qj
  have hx' : qj⁻¹ * x * qj ≠ -qi := by
    intro h
    apply hx
    have : x = qj * (qj⁻¹ * x * qj) * qj⁻¹ := by
      simp only [mul_assoc, mul_inv_cancel₀ hj0, mul_one, mul_inv_cancel_left₀ hj0]
    rw [this, h, qj_inv]
    ext <;> simp
  obtain ⟨n, c⟩ := hopfLiftPlus_spec h0' h1' hx'
  refine ⟨by rw [hopfLiftMinus, norm_mul, norm_qj, n, one_mul], ?_⟩
  rw [hopfLiftMinus, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc qi, ← mul_assoc (hopfLiftPlus _),
    ← mul_assoc (hopfLiftPlus _), c]
  simp only [mul_assoc, mul_inv_cancel₀ hj0, mul_one, mul_inv_cancel_left₀ hj0]

theorem linkMap_pair {u w : Quaternion ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    linkMap (quaternionPair u (u⁻¹ * w) hu (by rw [norm_mul, norm_inv, hu, hw]; simp)) =
      (conjQi u hu, ⟨w, hw⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show leftQuaternion _ * qi * (leftQuaternion _)⁻¹ = u * qi * u⁻¹
    rw [leftQuaternion_pair]
  · show leftQuaternion _ * rightQuaternion _ = w
    rw [leftQuaternion_pair, rightQuaternion_pair, mul_inv_cancel_left₀ (unit_ne_zero hu)]

theorem quaternionLink_surjective : Surjective quaternionLink := by
  rintro ⟨x, w⟩
  by_cases hx : x.val = -qi
  · have hx' : x.val ≠ qi := by
      rw [hx]; intro h; have := congrArg (·.imI) h; simp at this; linarith
    obtain ⟨n, c⟩ := hopfLiftMinus_spec x.property.1 x.property.2 hx'
    refine ⟨Quotient.mk _ (quaternionPair _ ((hopfLiftMinus x.val)⁻¹ * w.val) n
      (by simp [norm_mul, n, w.property])), ?_⟩
    rw [quaternionLink_mk, linkMap_pair n w.property]
    exact Prod.ext (Subtype.ext c) rfl
  · obtain ⟨n, c⟩ := hopfLiftPlus_spec x.property.1 x.property.2 hx
    refine ⟨Quotient.mk _ (quaternionPair _ ((hopfLiftPlus x.val)⁻¹ * w.val) n
      (by simp [norm_mul, n, w.property])), ?_⟩
    rw [quaternionLink_mk, linkMap_pair n w.property]
    exact Prod.ext (Subtype.ext c) rfl

end HopfLink

section HopfTopology

theorem contDiff_coeComplex : ContDiff ℝ ∞ (fun z : ℂ => (z : Quaternion ℝ)) :=
  (LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap).contDiff

theorem contDiff_leftQuaternion : ContDiff ℝ ∞ leftQuaternion := by
  unfold leftQuaternion
  exact (contDiff_coeComplex.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).add
    (contDiff_const.mul (contDiff_coeComplex.comp (contDiff_apply ℝ ℂ (1 : Fin 2))))

theorem contDiff_rightQuaternion : ContDiff ℝ ∞ rightQuaternion := by
  unfold rightQuaternion
  exact (contDiff_coeComplex.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).add
    ((contDiff_coeComplex.comp (contDiff_apply ℝ ℂ (1 : Fin 2))).mul contDiff_const)

theorem continuous_hermitianNorm : Continuous hermitianNorm := by
  unfold hermitianNorm
  fun_prop

theorem unitVector_isCompact : IsCompact {s : Fin 2 → ℂ | hermitianNorm s = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_hermitianNorm continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 1)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := hermitianNorm_sq s
  have hs' : hermitianNorm s = 1 := hs
  rw [hs', Fin.sum_univ_two] at h
  have h0 := Complex.normSq_nonneg (s 0)
  have h1 := Complex.normSq_nonneg (s 1)
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · linarith
  · linarith

instance unitVector_compactSpace : CompactSpace UnitVector :=
  isCompact_iff_compactSpace.1 unitVector_isCompact

theorem continuous_linkMap : Continuous linkMap := by
  have hL : Continuous fun p : UnitVector × UnitVector => leftQuaternion p.1.val :=
    contDiff_leftQuaternion.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hR : Continuous fun p : UnitVector × UnitVector => rightQuaternion p.2.val :=
    contDiff_rightQuaternion.continuous.comp (continuous_subtype_val.comp continuous_snd)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (hL.mul hR) _)
  exact (hL.mul continuous_const).mul (hL.inv₀ fun p => unit_ne_zero (leftQuaternion_unit p.1))

theorem continuous_quaternionLink : Continuous quaternionLink :=
  continuous_quot_lift _ continuous_linkMap

/-- `quaternionLink` as a homeomorphism. -/
def quaternionLinkHomeo : SpinorQuotient ≃ₜ ImaginaryUnit × QuaternionUnit :=
  continuous_quaternionLink.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective quaternionLink ⟨quaternionLink_injective, quaternionLink_surjective⟩)

theorem quaternionLinkHomeo_apply (h : SpinorQuotient) : quaternionLinkHomeo h = quaternionLink h := rfl

end HopfTopology

section SpinorAtlas

/-- A linear identification of `ℝ² × ℝ³` with `ℝ⁵`. -/
def modelFiveEquiv : (RModel 2 × RModel 3) ≃L[ℝ] RModel 5 :=
  (LinearEquiv.ofFinrankEq (RModel 2 × RModel 3) (RModel 5) (by simp)).toContinuousLinearEquiv

/-- The product of spheres modelled on `ℝ⁵`. -/
def sphereProductFiveAtlas : RealAtlas (RModel 5) (ImaginaryUnit × QuaternionUnit) :=
  letI := sphereProductAtlas.charts
  ⟨realModelChange modelFiveEquiv, by
    have := sphereProductAtlas.smooth
    exact realModelChange_isManifold modelFiveEquiv⟩

/-- The smooth structure of `(S³ × S³)/S¹`, from `S² × S³`. -/
def spinorQuotientAtlas : RealAtlas (RModel 5) SpinorQuotient :=
  letI := sphereProductFiveAtlas.charts
  ⟨ManifoldAtlasTransport.chartedSpace quaternionLinkHomeo.symm, by
    have := sphereProductFiveAtlas.smooth
    exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 5) ∞ quaternionLinkHomeo.symm⟩

theorem quaternionLinkHomeo_smooth :
    letI := spinorQuotientAtlas.charts
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) ∞ quaternionLinkHomeo ∧
    ContMDiff 𝓘(ℝ,RModel 2 × RModel 3) 𝓘(ℝ,RModel 5) ∞ quaternionLinkHomeo.symm := by
  let := sphereProductAtlas.charts
  let := sphereProductFiveAtlas.charts
  let := spinorQuotientAtlas.charts
  have h := transport_real_smooth (E := RModel 5) quaternionLinkHomeo.symm
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact (realModelChange_target_iff (M := ImaginaryUnit × QuaternionUnit) modelFiveEquiv).2 (h.2 x)
  · exact (realModelChange_source_iff (M := ImaginaryUnit × QuaternionUnit) modelFiveEquiv).2 (h.1 y)

theorem quaternionLink_spec :
    letI := spinorQuotientAtlas.charts
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) ∞ quaternionLink ∧
    ∀ p : UnitVector × UnitVector,
      let u := leftQuaternion p.1.val
      let v := rightQuaternion p.2.val
      ((quaternionLink (Quotient.mk oppositeWeightSetoid p)).1.val,
       (quaternionLink (Quotient.mk oppositeWeightSetoid p)).2.val) = (u*qi*u⁻¹,u*v) :=
  ⟨quaternionLinkHomeo_smooth.1, fun _ => rfl⟩

/-- The inverse of `quaternionLink`. -/
def quaternionLinkInverse : ImaginaryUnit × QuaternionUnit → SpinorQuotient := quaternionLinkHomeo.symm

theorem quaternionLinkInverse_spec :
    letI := spinorQuotientAtlas.charts
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 2 × RModel 3) 𝓘(ℝ,RModel 5) ∞ quaternionLinkInverse ∧
    LeftInverse quaternionLinkInverse quaternionLink ∧ RightInverse quaternionLinkInverse quaternionLink ∧
    ∀ y : ImaginaryUnit × QuaternionUnit,
      (y.1.val ≠ -qi → ∃ hu : ‖hopfLiftPlus y.1.val‖ = 1,
        ∃ hv : ‖(hopfLiftPlus y.1.val)⁻¹*y.2.val‖ = 1,
        quaternionLinkInverse y = Quotient.mk oppositeWeightSetoid
          (quaternionPair (hopfLiftPlus y.1.val) ((hopfLiftPlus y.1.val)⁻¹*y.2.val) hu hv)) ∧
      (y.1.val ≠ qi → ∃ hu : ‖hopfLiftMinus y.1.val‖ = 1,
        ∃ hv : ‖(hopfLiftMinus y.1.val)⁻¹*y.2.val‖ = 1,
        quaternionLinkInverse y = Quotient.mk oppositeWeightSetoid
          (quaternionPair (hopfLiftMinus y.1.val) ((hopfLiftMinus y.1.val)⁻¹*y.2.val) hu hv)) := by
  refine ⟨quaternionLinkHomeo_smooth.2, quaternionLinkHomeo.symm_apply_apply,
    quaternionLinkHomeo.apply_symm_apply, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨n, c⟩ := hopfLiftPlus_spec y.1.property.1 y.1.property.2 hy
    refine ⟨n, by simp [norm_mul, n, y.2.property], ?_⟩
    apply quaternionLinkHomeo.injective
    rw [quaternionLinkInverse, quaternionLinkHomeo.apply_symm_apply, quaternionLinkHomeo_apply,
      quaternionLink_mk, linkMap_pair n y.2.property]
    exact Prod.ext (Subtype.ext c.symm) rfl
  · obtain ⟨n, c⟩ := hopfLiftMinus_spec y.1.property.1 y.1.property.2 hy
    refine ⟨n, by simp [norm_mul, n, y.2.property], ?_⟩
    apply quaternionLinkHomeo.injective
    rw [quaternionLinkInverse, quaternionLinkHomeo.apply_symm_apply, quaternionLinkHomeo_apply,
      quaternionLink_mk, linkMap_pair n y.2.property]
    exact Prod.ext (Subtype.ext c.symm) rfl

end SpinorAtlas

section Slices

open Quaternion

attribute [local simp] Quaternion.re_mul Quaternion.imI_mul Quaternion.imJ_mul Quaternion.imK_mul

theorem unit_inv_eq_star {u : Quaternion ℝ} (hu : ‖u‖ = 1) : u⁻¹ = star u := by
  have h : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, mul_one]; rfl
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem conjQi_imI (s : UnitVector) :
    (conjQi (leftQuaternion s.val) (leftQuaternion_unit s)).val.imI =
      Complex.normSq (s.val 0) - Complex.normSq (s.val 1) := by
  show (leftQuaternion s.val * qi * (leftQuaternion s.val)⁻¹).imI = _
  rw [unit_inv_eq_star (leftQuaternion_unit s)]
  obtain ⟨a1, a2, a3, a4⟩ := leftQuaternion_comps s.val
  simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, a1, a2, a3, a4,
    qi_re, qi_imI, qi_imJ, qi_imK, Complex.normSq_apply]
  ring

theorem normSq_sum (s : UnitVector) : Complex.normSq (s.val 0) + Complex.normSq (s.val 1) = 1 := by
  have h := hermitianNorm_sq s.val
  rw [s.property, Fin.sum_univ_two] at h
  linarith

theorem imaginary_eq_neg_qi_iff (x : ImaginaryUnit) : x.val = -qi ↔ x.val.imI = -1 := by
  constructor
  · intro h; rw [h]; simp
  · intro h
    have hn := quaternion_norm_sq x.val
    rw [x.property.2, x.property.1, h] at hn
    have hJ : x.val.imJ = 0 := by nlinarith [sq_nonneg x.val.imJ, sq_nonneg x.val.imK]
    have hK : x.val.imK = 0 := by nlinarith [sq_nonneg x.val.imJ, sq_nonneg x.val.imK]
    ext <;> simp [x.property.1, h, hJ, hK]

theorem imaginary_eq_qi_iff (x : ImaginaryUnit) : x.val = qi ↔ x.val.imI = 1 := by
  constructor
  · intro h; rw [h]; simp
  · intro h
    have hn := quaternion_norm_sq x.val
    rw [x.property.2, x.property.1, h] at hn
    have hJ : x.val.imJ = 0 := by nlinarith [sq_nonneg x.val.imJ, sq_nonneg x.val.imK]
    have hK : x.val.imK = 0 := by nlinarith [sq_nonneg x.val.imJ, sq_nonneg x.val.imK]
    ext <;> simp [x.property.1, h, hJ, hK]

/-- The pole avoided by the `i`-th slice. -/
def slicePole (i : Fin 2) : Quaternion ℝ := if i = 0 then -qi else qi

theorem linkMap_ne_pole_iff (i : Fin 2) (p : UnitVector × UnitVector) :
    (linkMap p).1.val ≠ slicePole i ↔ p.1.val i ≠ 0 := by
  have hs := normSq_sum p.1
  have hI : (linkMap p).1.val.imI = _ := conjQi_imI p.1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [show slicePole 0 = -qi from rfl, Ne, imaginary_eq_neg_qi_iff]
    rw [hI, Ne, ← Complex.normSq_eq_zero]
    constructor <;> intro h h' <;> apply h <;> linarith
  · rw [show slicePole 1 = qi from rfl, Ne, imaginary_eq_qi_iff]
    rw [hI, Ne, ← Complex.normSq_eq_zero]
    constructor <;> intro h h' <;> apply h <;> linarith

/-- Pairs whose `i`-th first coordinate is a positive real number. -/
abbrev PositiveSlice (i : Fin 2) := {p : UnitVector × UnitVector // (p.1.val i).im = 0 ∧ 0 < (p.1.val i).re}

/-- The slice in the quotient. -/
def sliceInclusion (i : Fin 2) (p : PositiveSlice i) : SpinorQuotient := Quotient.mk _ p.val

/-- The phase normalising the `i`-th coordinate. -/
def slicePhase (z : ℂ) : ℂ := star z / (‖z‖ : ℂ)

theorem norm_slicePhase {z : ℂ} (hz : z ≠ 0) : ‖slicePhase z‖ = 1 := by
  simp [slicePhase, hz]

theorem slicePhase_mul {z : ℂ} (hz : z ≠ 0) : slicePhase z * z = (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [slicePhase, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq, mul_div_assoc,
    div_self hn, mul_one]

/-- Normalising a pair into the `i`-th slice. -/
def normalizeSlice (i : Fin 2) (p : UnitVector × UnitVector) (h : p.1.val i ≠ 0) : PositiveSlice i :=
  ⟨(⟨slicePhase (p.1.val i) • p.1.val, by rw [hermitianNorm_smul, norm_slicePhase h, p.1.property, one_mul]⟩,
    ⟨(slicePhase (p.1.val i))⁻¹ • p.2.val, by
      rw [hermitianNorm_smul, norm_inv, norm_slicePhase h, p.2.property, inv_one, one_mul]⟩), by
    show ((slicePhase (p.1.val i) • p.1.val) i).im = 0 ∧ 0 < ((slicePhase (p.1.val i) • p.1.val) i).re
    rw [Pi.smul_apply, smul_eq_mul, slicePhase_mul h]
    simp [h]⟩

theorem normalizeSlice_rel (i : Fin 2) (p : UnitVector × UnitVector) (h : p.1.val i ≠ 0) :
    oppositeWeightSetoid p (normalizeSlice i p h).val :=
  ⟨slicePhase (p.1.val i), norm_slicePhase h, rfl, rfl⟩

theorem mem_range_sliceInclusion_iff (i : Fin 2) (z : SpinorQuotient) :
    z ∈ range (sliceInclusion i) ↔ (quaternionLink z).1.val ≠ slicePole i := by
  induction z using Quotient.inductionOn with | h p => ?_
  rw [quaternionLink_mk, linkMap_ne_pole_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hq' : quaternionLink (sliceInclusion i q) = quaternionLink (Quotient.mk _ p) := by rw [hq]
    rw [sliceInclusion, quaternionLink_mk, quaternionLink_mk] at hq'
    rw [← linkMap_ne_pole_iff, ← hq', linkMap_ne_pole_iff]
    intro h0; have := q.property.2; rw [h0] at this; simp at this
  · intro h
    exact ⟨normalizeSlice i p h, (Quotient.sound (normalizeSlice_rel i p h)).symm⟩

/-- The open image of a slice. -/
def sliceOpen (i : Fin 2) : TopologicalSpace.Opens SpinorQuotient := ⟨range (sliceInclusion i),by
  have : range (sliceInclusion i) = quaternionLink ⁻¹' {y | y.1.val ≠ slicePole i} := by
    ext z; exact mem_range_sliceInclusion_iff i z
  rw [this]
  exact (isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)).preimage
    continuous_quaternionLink⟩

theorem sliceCover : (⋃ i : Fin 2, (sliceOpen i : Set SpinorQuotient)) = univ := by
  refine eq_univ_of_forall fun z => ?_
  induction z using Quotient.inductionOn with | h p => ?_
  have : p.1.val 0 ≠ 0 ∨ p.1.val 1 ≠ 0 := by
    by_contra hc; push Not at hc
    have := normSq_sum p.1
    rw [hc.1, hc.2] at this; simp at this
  rcases this with h | h
  · exact mem_iUnion.2 ⟨0, normalizeSlice 0 p h, (Quotient.sound (normalizeSlice_rel 0 p h)).symm⟩
  · exact mem_iUnion.2 ⟨1, normalizeSlice 1 p h, (Quotient.sound (normalizeSlice_rel 1 p h)).symm⟩

theorem sliceInclusion_injective (i : Fin 2) : Injective (sliceInclusion i) := by
  intro p q h
  obtain ⟨t, ht, h1, h2⟩ := Quotient.exact h
  have hpi := p.property
  have hqi := q.property
  have hti : q.val.1.val i = t * p.val.1.val i := by rw [h1]; rfl
  have hp0 : p.val.1.val i ≠ 0 := by intro h0; rw [h0] at hpi; simp at hpi
  have hpr : p.val.1.val i = ((p.val.1.val i).re : ℂ) := Complex.ext rfl (by simp [hpi.1])
  have hqr : q.val.1.val i = ((q.val.1.val i).re : ℂ) := Complex.ext rfl (by simp [hqi.1])
  have htr : t = (((q.val.1.val i).re / (p.val.1.val i).re : ℝ) : ℂ) := by
    rw [eq_div_of_mul_eq hp0 hti.symm, Complex.ofReal_div, ← hpr, ← hqr]
  have ht1 : t = 1 := by
    rw [htr] at ht ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hqi.2 hpi.2)] at ht
    rw [ht]; simp
  subst ht1
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [h1, one_smul]
  · rw [h2, inv_one, one_smul]

end Slices

section QuaternionSmooth

/-- The Hopf lift used on the `i`-th slice. -/
def sliceLift (i : Fin 2) (x : Quaternion ℝ) : Quaternion ℝ := if i = 0 then hopfLiftPlus x else hopfLiftMinus x

theorem contDiff_qre : ContDiff ℝ ∞ (fun u : Quaternion ℝ => u.re) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp Quaternion.linearIsometryEquivTuple.contDiff

theorem contDiff_qimI : ContDiff ℝ ∞ (fun u : Quaternion ℝ => u.imI) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp Quaternion.linearIsometryEquivTuple.contDiff

theorem contDiff_qimJ : ContDiff ℝ ∞ (fun u : Quaternion ℝ => u.imJ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp Quaternion.linearIsometryEquivTuple.contDiff

theorem contDiff_qimK : ContDiff ℝ ∞ (fun u : Quaternion ℝ => u.imK) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp Quaternion.linearIsometryEquivTuple.contDiff

theorem contDiff_complex_mk {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

theorem contDiffAt_complex_mk {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The first vector of a quaternion. -/
def leftVec (u : Quaternion ℝ) : Fin 2 → ℂ := ![⟨u.re,u.imI⟩,⟨u.imJ,-u.imK⟩]

/-- The second vector of a quaternion. -/
def rightVec (v : Quaternion ℝ) : Fin 2 → ℂ := ![⟨v.re,v.imI⟩,⟨v.imJ,v.imK⟩]

@[simp] theorem leftVec_zero_re (u : Quaternion ℝ) : (leftVec u 0).re = u.re := rfl
@[simp] theorem leftVec_zero_im (u : Quaternion ℝ) : (leftVec u 0).im = u.imI := rfl
@[simp] theorem leftVec_one_re (u : Quaternion ℝ) : (leftVec u 1).re = u.imJ := rfl
@[simp] theorem leftVec_one_im (u : Quaternion ℝ) : (leftVec u 1).im = -u.imK := rfl

theorem sliceLift_zero : sliceLift 0 = hopfLiftPlus := funext fun _ => if_pos rfl
theorem sliceLift_one : sliceLift 1 = hopfLiftMinus := funext fun _ => if_neg (by decide)

theorem contDiff_leftVec : ContDiff ℝ ∞ leftVec := by
  refine contDiff_pi.2 fun k => ?_
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · exact contDiff_complex_mk contDiff_qre contDiff_qimI
  · exact contDiff_complex_mk contDiff_qimJ contDiff_qimK.neg

theorem contDiff_rightVec : ContDiff ℝ ∞ rightVec := by
  refine contDiff_pi.2 fun k => ?_
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · exact contDiff_complex_mk contDiff_qre contDiff_qimI
  · exact contDiff_complex_mk contDiff_qimJ contDiff_qimK

theorem quaternionPair_val (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (quaternionPair u v hu hv).1.val = leftVec u ∧ (quaternionPair u v hu hv).2.val = rightVec v :=
  ⟨rfl, rfl⟩

theorem contDiffAt_qinv {x : Quaternion ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun y : Quaternion ℝ => y⁻¹) x := by
  have h := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 x hx)
  rw [Ring.inverse_eq_inv'] at h
  exact h

theorem contDiffAt_hopfLiftPlus {x : Quaternion ℝ} (hx : 1 - x * qi ≠ 0) :
    ContDiffAt ℝ ∞ hopfLiftPlus x := by
  have hl : ContDiff ℝ ∞ (fun x : Quaternion ℝ => 1 - x * qi) := contDiff_const.sub (contDiff_id.mul contDiff_const)
  have hn : ContDiffAt ℝ ∞ (fun x : Quaternion ℝ => ‖1 - x * qi‖) x :=
    (contDiffAt_norm ℝ hx).comp x hl.contDiffAt
  exact (hn.inv (norm_ne_zero_iff.2 hx)).smul hl.contDiffAt

theorem contDiffAt_hopfLiftMinus {x : Quaternion ℝ} (hx : 1 - (qj⁻¹ * x * qj) * qi ≠ 0) :
    ContDiffAt ℝ ∞ hopfLiftMinus x := by
  have hc : ContDiff ℝ ∞ (fun x : Quaternion ℝ => qj⁻¹ * x * qj) := (contDiff_const.mul contDiff_id).mul contDiff_const
  have h2 : ContDiffAt ℝ ∞ (hopfLiftPlus ∘ fun x => qj⁻¹ * x * qj) x :=
    (contDiffAt_hopfLiftPlus hx).comp x hc.contDiffAt
  exact contDiffAt_const.mul h2

end QuaternionSmooth

section SliceHomeo

open Quaternion

attribute [local simp] Quaternion.re_mul Quaternion.imI_mul Quaternion.imJ_mul Quaternion.imK_mul


theorem imI_gt_neg_one (x : ImaginaryUnit) (hx : x.val ≠ -qi) : -1 < x.val.imI := by
  have hn := quaternion_norm_sq x.val
  rw [x.property.2, x.property.1] at hn
  have h1 : x.val.imI ≠ -1 := fun h => hx ((imaginary_eq_neg_qi_iff x).2 h)
  have h2 : -1 ≤ x.val.imI := by nlinarith [sq_nonneg x.val.imJ, sq_nonneg x.val.imK, sq_nonneg (x.val.imI + 1)]
  exact lt_of_le_of_ne h2 (Ne.symm h1)

theorem hopfLiftPlus_comps (x : ImaginaryUnit) (hx : x.val ≠ -qi) :
    (hopfLiftPlus x.val).imI = 0 ∧ 0 < (hopfLiftPlus x.val).re := by
  have hr : 0 < (‖1 - x.val * qi‖⁻¹ : ℝ) :=
    inv_pos.2 (norm_pos_iff.2 (one_sub_mul_qi_ne_zero hx))
  have h0 := x.property.1
  have hI := imI_gt_neg_one x hx
  refine ⟨?_, ?_⟩
  · simp [hopfLiftPlus, h0]
  · simp only [hopfLiftPlus, Quaternion.re_smul, smul_eq_mul, Quaternion.re_sub, Quaternion.re_one,
      Quaternion.re_mul, qi_re, qi_imI, qi_imJ, qi_imK]
    apply mul_pos hr; linarith

theorem sliceLift_spec (i : Fin 2) (x : ImaginaryUnit) (hx : x.val ≠ slicePole i) :
    ‖sliceLift i x.val‖ = 1 ∧ sliceLift i x.val * qi * (sliceLift i x.val)⁻¹ = x.val ∧
      ((leftVec (sliceLift i x.val)) i).im = 0 ∧ 0 < ((leftVec (sliceLift i x.val)) i).re := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hx' : x.val ≠ -qi := hx
    obtain ⟨n, c⟩ := hopfLiftPlus_spec x.property.1 x.property.2 hx'
    obtain ⟨c1, c2⟩ := hopfLiftPlus_comps x hx'
    rw [sliceLift_zero]
    exact ⟨n, c, by simpa using c1, by simpa using c2⟩
  · have hx' : x.val ≠ qi := hx
    obtain ⟨n, c⟩ := hopfLiftMinus_spec x.property.1 x.property.2 hx'
    obtain ⟨h0', h1'⟩ := conj_qj_imaginary x.property.1 x.property.2
    let x' : ImaginaryUnit := ⟨qj⁻¹ * x.val * qj, h0', h1'⟩
    have hj0 : qj ≠ 0 := unit_ne_zero norm_qj
    have hx'' : x'.val ≠ -qi := by
      intro h
      apply hx'
      have : x.val = qj * x'.val * qj⁻¹ := by
        show x.val = qj * (qj⁻¹ * x.val * qj) * qj⁻¹
        simp only [mul_assoc, mul_inv_cancel₀ hj0, mul_one, mul_inv_cancel_left₀ hj0]
      rw [this, h, qj_inv]
      ext <;> simp
    obtain ⟨c1, c2⟩ := hopfLiftPlus_comps x' hx''
    rw [sliceLift_one]
    refine ⟨n, c, ?_, ?_⟩
    · have : (hopfLiftPlus (qj⁻¹ * x.val * qj)).imI = 0 := c1
      simp [hopfLiftMinus, this]
    · have : 0 < (hopfLiftPlus (qj⁻¹ * x.val * qj)).re := c2
      simpa [hopfLiftMinus] using this

/-- The point of the `i`-th slice over a point of `S² × S³` off the pole. -/
def sliceSection (i : Fin 2) (y : ImaginaryUnit × QuaternionUnit) (hy : y.1.val ≠ slicePole i) :
    PositiveSlice i :=
  ⟨quaternionPair (sliceLift i y.1.val) ((sliceLift i y.1.val)⁻¹ * y.2.val) (sliceLift_spec i y.1 hy).1
    (by simp [norm_mul, (sliceLift_spec i y.1 hy).1, y.2.property]),
    (sliceLift_spec i y.1 hy).2.2⟩

theorem quaternionLink_sliceSection (i : Fin 2) (y : ImaginaryUnit × QuaternionUnit)
    (hy : y.1.val ≠ slicePole i) :
    quaternionLink (sliceInclusion i (sliceSection i y hy)) = y := by
  rw [sliceInclusion, quaternionLink_mk]
  refine (linkMap_pair (sliceLift_spec i y.1 hy).1 y.2.property).trans ?_
  exact Prod.ext (Subtype.ext (sliceLift_spec i y.1 hy).2.1) rfl

theorem contDiffAt_sliceLift (i : Fin 2) {x : Quaternion ℝ} (hx : x ≠ slicePole i) (_h0 : x.re = 0)
    (_h1 : ‖x‖ = 1) : ContDiffAt ℝ ∞ (sliceLift i) x := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [sliceLift_zero]; exact contDiffAt_hopfLiftPlus (one_sub_mul_qi_ne_zero hx)
  · have hx' : x ≠ qi := hx
    have hj0 : qj ≠ 0 := unit_ne_zero norm_qj
    have hx'' : qj⁻¹ * x * qj ≠ -qi := by
      intro h
      apply hx'
      have : x = qj * (qj⁻¹ * x * qj) * qj⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel₀ hj0, mul_one, mul_inv_cancel_left₀ hj0]
      rw [this, h, qj_inv]
      ext <;> simp
    rw [sliceLift_one]; exact contDiffAt_hopfLiftMinus (one_sub_mul_qi_ne_zero hx'')

theorem continuous_sliceLift (i : Fin 2) :
    ContinuousOn (sliceLift i) {x | x ≠ slicePole i ∧ x.re = 0 ∧ ‖x‖ = 1} := fun _ hx =>
  (contDiffAt_sliceLift i hx.1 hx.2.1 hx.2.2).continuousAt.continuousWithinAt

/-- A slice is homeomorphic to its open image. -/
def sliceHomeo (i : Fin 2) : PositiveSlice i ≃ₜ sliceOpen i where
  toFun p := ⟨sliceInclusion i p, p, rfl⟩
  invFun z := sliceSection i (quaternionLink z.val) ((mem_range_sliceInclusion_iff i z.val).1 z.property)
  left_inv p := by
    apply sliceInclusion_injective i
    apply quaternionLink_injective
    rw [quaternionLink_sliceSection]
  right_inv z := by
    apply Subtype.ext
    apply quaternionLink_injective
    exact quaternionLink_sliceSection i _ _
  continuous_toFun := Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtype_val) _
  continuous_invFun := by
    have hq : Continuous fun z : sliceOpen i => quaternionLink z.val :=
      continuous_quaternionLink.comp continuous_subtype_val
    have hx : Continuous fun z : sliceOpen i => (quaternionLink z.val).1.val :=
      continuous_subtype_val.comp (continuous_fst.comp hq)
    have hw : Continuous fun z : sliceOpen i => (quaternionLink z.val).2.val :=
      continuous_subtype_val.comp (continuous_snd.comp hq)
    have hu : Continuous fun z : sliceOpen i => sliceLift i (quaternionLink z.val).1.val := by
      refine (continuous_sliceLift i).comp_continuous hx fun z => ?_
      exact ⟨(mem_range_sliceInclusion_iff i z.val).1 z.property, (quaternionLink z.val).1.property⟩
    have hu0 : ∀ z : sliceOpen i, sliceLift i (quaternionLink z.val).1.val ≠ 0 := fun z =>
      unit_ne_zero (sliceLift_spec i _ ((mem_range_sliceInclusion_iff i z.val).1 z.property)).1
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (Continuous.subtype_mk ?_ _)) _
    · exact contDiff_leftVec.continuous.comp hu
    · exact contDiff_rightVec.continuous.comp ((hu.inv₀ hu0).mul hw)

/-- The smooth structure of a slice, from its open image. -/
def positiveSliceAtlas (i : Fin 2) : RealAtlas (RModel 5) (PositiveSlice i) :=
  letI := spinorQuotientAtlas.charts
  ⟨ManifoldAtlasTransport.chartedSpace (sliceHomeo i).symm, by
    have := spinorQuotientAtlas.smooth
    exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 5) ∞ (sliceHomeo i).symm⟩

theorem sliceHomeo_smooth (i : Fin 2) :
    letI := (positiveSliceAtlas i).charts
    letI := spinorQuotientAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ (sliceHomeo i) ∧
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ (sliceHomeo i).symm := by
  let := spinorQuotientAtlas.charts
  have h := transport_real_smooth (E := RModel 5) (sliceHomeo i).symm
  exact ⟨h.2, h.1⟩

/-- A slice is diffeomorphic to its open image. -/
def sliceDiffeomorph (i : Fin 2) :
    letI := (positiveSliceAtlas i).charts
    letI := spinorQuotientAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) (PositiveSlice i) (sliceOpen i) ∞ //
      ∀ p, (e p).val = Quotient.mk oppositeWeightSetoid p.val} :=
  letI := (positiveSliceAtlas i).charts
  letI := spinorQuotientAtlas.charts
  ⟨{ toEquiv := (sliceHomeo i).toEquiv
     contMDiff_toFun := (sliceHomeo_smooth i).1
     contMDiff_invFun := (sliceHomeo_smooth i).2 }, fun _ => rfl⟩

end SliceHomeo

section LinkFactor

open Quaternion

/-- The unit matrices of the node. -/
abbrev Link := {A : Node // ‖A.val‖ = 1}

theorem link_ne_zero (x : Link) : x.val.val ≠ 0 := by
  intro h; have := x.property; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The link inside the smooth part of the node. -/
def linkInclusion (x : Link) : nodePuncture := ⟨x.val,link_ne_zero x⟩

theorem outer_det (s l : Fin 2 → ℂ) : (outer s l).det = 0 := by
  rw [Matrix.det_fin_two]; simp only [outer]; ring

/-- The unit matrix `s lᵀ` of a pair of unit vectors. -/
def outerLink (p : UnitVector × UnitVector) : Link :=
  ⟨⟨outer p.1.val p.2.val, outer_det _ _⟩, by rw [outer_frobeniusNorm, p.1.property, p.2.property, one_mul]⟩

theorem outer_smul (t : ℂ) (ht : t ≠ 0) (s l : Fin 2 → ℂ) : outer (t • s) (t⁻¹ • l) = outer s l := by
  funext a b
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem outerLink_respects (p q : UnitVector × UnitVector) (h : oppositeWeightSetoid p q) :
    outerLink p = outerLink q := by
  obtain ⟨t, ht, h1, h2⟩ := h
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  apply Subtype.ext; apply Subtype.ext
  show outer p.1.val p.2.val = outer q.1.val q.2.val
  rw [h1, h2, outer_smul t ht0]

/-- The matrix of a point of the quotient. -/
def linkOfSpinor (h : SpinorQuotient) : Link := Quotient.lift outerLink outerLink_respects h

theorem conj_mul_coeComplex (u : Quaternion ℝ) {c : ℂ} (hc : c ≠ 0) :
    (u * c) * qi * (u * c)⁻¹ = u * qi * u⁻¹ := by
  have ht0 : (c : Quaternion ℝ) ≠ 0 := by
    intro h0; rw [← norm_eq_zero, norm_coeComplex, norm_eq_zero] at h0; exact hc h0
  rw [mul_inv_rev, qi_eq]
  have hcomm : (c : Quaternion ℝ) * (Complex.I : Quaternion ℝ) = (Complex.I : Quaternion ℝ) * c :=
    coeComplex_commute _ _
  calc u * ↑c * ↑Complex.I * ((↑c)⁻¹ * u⁻¹) = u * (↑c * ↑Complex.I) * ((↑c)⁻¹ * u⁻¹) := by
        simp only [mul_assoc]
    _ = u * (↑Complex.I * ↑c) * ((↑c)⁻¹ * u⁻¹) := by rw [hcomm]
    _ = u * ↑Complex.I * u⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left₀ ht0]

/-- The retraction `A ↦ (u i u⁻¹, u v)` read off from the `j`-th column and the `i`-th row. -/
def linkRetraction (i j : Fin 2) (A : Fin 2 → Fin 2 → ℂ) : Quaternion ℝ × Quaternion ℝ :=
  (leftQuaternion (fun k => A k j) * qi * (leftQuaternion (fun k => A k j))⁻¹,
    leftQuaternion (fun k => A k j) * rightQuaternion (fun k => A i k / A i j))

theorem linkRetraction_outer (i j : Fin 2) (p : UnitVector × UnitVector)
    (h : outer p.1.val p.2.val i j ≠ 0) :
    linkRetraction i j (outer p.1.val p.2.val) = ((linkMap p).1.val, (linkMap p).2.val) := by
  have hs : p.1.val i ≠ 0 := left_ne_zero_of_mul h
  have hl : p.2.val j ≠ 0 := right_ne_zero_of_mul h
  have hcol : (fun k => outer p.1.val p.2.val k j) = p.2.val j • p.1.val := by
    funext k; simp [outer, mul_comm]
  have hrow : (fun k => outer p.1.val p.2.val i k / outer p.1.val p.2.val i j) = (p.2.val j)⁻¹ • p.2.val := by
    funext k; simp only [outer, Pi.smul_apply, smul_eq_mul]; field_simp
  have hl0 : (p.2.val j : Quaternion ℝ) ≠ 0 := by
    intro h0; rw [← norm_eq_zero, norm_coeComplex, norm_eq_zero] at h0; exact hl h0
  simp only [linkRetraction, hcol, hrow, leftQuaternion_smul, rightQuaternion_smul, coeComplex_inv]
  refine Prod.ext (conj_mul_coeComplex _ hl) ?_
  show leftQuaternion p.1.val * ↑(p.2.val j) * ((↑(p.2.val j))⁻¹ * rightQuaternion p.2.val) =
    leftQuaternion p.1.val * rightQuaternion p.2.val
  rw [mul_assoc, mul_inv_cancel_left₀ hl0]

theorem exists_matEntry_ne_zero {A : Mat} (h : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra hc; push Not at hc
  exact h (funext fun i => funext fun j => hc i j)

theorem linkOfSpinor_injective : Injective linkOfSpinor := by
  intro a b hab
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  have hm : outer p.1.val p.2.val = outer q.1.val q.2.val :=
    congrArg (fun x : Link => x.val.val) hab
  obtain ⟨i, j, hij⟩ := exists_matEntry_ne_zero (link_ne_zero (outerLink p))
  have hij' : outer q.1.val q.2.val i j ≠ 0 := by rw [← hm]; exact hij
  have e := (linkRetraction_outer i j p hij).symm.trans ((congrArg (linkRetraction i j) hm).trans
    (linkRetraction_outer i j q hij'))
  apply quaternionLink_injective
  rw [quaternionLink_mk, quaternionLink_mk]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem rank_one_entry {A : Mat} (hA : A.det = 0) (i j k m : Fin 2) :
    A k m * A i j = A k j * A i m := by
  rw [Matrix.det_fin_two] at hA
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp <;>
    first | ring1 | linear_combination hA | linear_combination -hA

theorem sum_star_outer {s : Fin 2 → ℂ} (hs : hermitianNorm s = 1) (w : Fin 2 → ℂ) :
    (fun k => ∑ l, star (s l) * outer s w l k) = w := by
  have h := hermitianNorm_sq s
  rw [hs, Fin.sum_univ_two] at h
  have h' : star (s 0) * s 0 + star (s 1) * s 1 = 1 := by
    have e : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
      rw [mul_comm]; exact Complex.mul_conj z
    rw [e, e]
    exact_mod_cast (by linarith : Complex.normSq (s 0) + Complex.normSq (s 1) = 1)
  funext k
  simp only [outer, Fin.sum_univ_two]
  linear_combination (w k) * h'

theorem normalizedFactor_vector (A : Link) (i j : Fin 2) (h : A.val.val i j ≠ 0) :
    let v : Fin 2 → ℂ := fun k => A.val.val k j
    let s : Fin 2 → ℂ := fun k => star (A.val.val i j) / (‖A.val.val i j‖ : ℂ) * v k / (hermitianNorm v : ℂ)
    hermitianNorm s = 1 ∧ A.val.val = outer s (fun k => ∑ l, star (s l) * A.val.val l k) := by
  intro v s
  have hv0 : hermitianNorm v ≠ 0 := by
    intro h0
    have h2 := hermitianNorm_sq v
    rw [h0, Fin.sum_univ_two] at h2
    have := Complex.normSq_nonneg (v 0)
    have := Complex.normSq_nonneg (v 1)
    have hvi : Complex.normSq (v i) = 0 := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · linarith
      · linarith
    exact h (Complex.normSq_eq_zero.1 hvi)
  set c : ℂ := star (A.val.val i j) / (‖A.val.val i j‖ : ℂ) / (hermitianNorm v : ℂ)
  have hsc : s = c • v := by
    funext k; simp only [s, c, Pi.smul_apply, smul_eq_mul]; ring
  have hc0 : c ≠ 0 := by
    simp only [c]
    refine div_ne_zero (div_ne_zero (by simpa using h) ?_) (by exact_mod_cast hv0)
    exact_mod_cast norm_ne_zero_iff.2 h
  have hcn : ‖c‖ * hermitianNorm v = 1 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, Complex.star_def,
      Complex.norm_conj,
      abs_of_nonneg (hermitianNorm_nonneg v)]
    field_simp [norm_ne_zero_iff.2 h]
  have hs1 : hermitianNorm s = 1 := by rw [hsc, hermitianNorm_smul, hcn]
  refine ⟨hs1, ?_⟩
  have hA : A.val.val = outer s (c⁻¹ • fun k => A.val.val i k / A.val.val i j) := by
    rw [hsc, outer_smul c hc0]
    funext a b
    simp only [outer, v]
    field_simp
    exact rank_one_entry A.val.property i j a b
  conv_rhs => rw [hA, sum_star_outer hs1, ← hA]

/-- The normalized factorization of a unit matrix of the node with a nonzero entry. -/
def normalizedFactor (A : Link) (i j : Fin 2) (h : A.val.val i j ≠ 0) : UnitVector × UnitVector :=
  let v : Fin 2 → ℂ := fun k => A.val.val k j
  let s : Fin 2 → ℂ := fun k => star (A.val.val i j) / (‖A.val.val i j‖ : ℂ) * v k / (hermitianNorm v : ℂ)
  (⟨s,(normalizedFactor_vector A i j h).1⟩, ⟨fun k => ∑ l, star (s l) * A.val.val l k,by
    have h2 := congrArg norm (normalizedFactor_vector A i j h).2
    rw [A.property, outer_frobeniusNorm, (normalizedFactor_vector A i j h).1, one_mul] at h2
    exact h2.symm⟩)

theorem outerLink_normalizedFactor (A : Link) (i j : Fin 2) (h : A.val.val i j ≠ 0) :
    outerLink (normalizedFactor A i j h) = A := by
  apply Subtype.ext; apply Subtype.ext
  exact (normalizedFactor_vector A i j h).2.symm

theorem linkOfSpinor_surjective : Surjective linkOfSpinor := by
  intro A
  obtain ⟨i, j, hij⟩ := exists_matEntry_ne_zero (link_ne_zero A)
  exact ⟨Quotient.mk _ (normalizedFactor A i j hij), outerLink_normalizedFactor A i j hij⟩

theorem continuous_outerLink : Continuous outerLink := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply b).comp (continuous_subtype_val.comp continuous_snd))

/-- The quotient is homeomorphic to the link. -/
def linkHomeo : SpinorQuotient ≃ₜ Link :=
  (continuous_quot_lift _ continuous_outerLink).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective linkOfSpinor ⟨linkOfSpinor_injective, linkOfSpinor_surjective⟩)

theorem linkHomeo_apply (h : SpinorQuotient) : linkHomeo h = linkOfSpinor h := rfl

/-- The smooth structure of the link, from the quotient. -/
def linkAtlas : RealAtlas (RModel 5) Link :=
  letI := spinorQuotientAtlas.charts
  ⟨ManifoldAtlasTransport.chartedSpace linkHomeo, by
    have := spinorQuotientAtlas.smooth
    exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 5) ∞ linkHomeo⟩

theorem linkHomeo_smooth :
    letI := spinorQuotientAtlas.charts
    letI := linkAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ linkHomeo ∧
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ linkHomeo.symm := by
  let := spinorQuotientAtlas.charts
  exact transport_real_smooth (E := RModel 5) linkHomeo

/-- The factorization `[s, l] ↦ s lᵀ` as a diffeomorphism onto the link. -/
def linkFactorization :
    letI := spinorQuotientAtlas.charts
    letI := linkAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) SpinorQuotient Link ∞ //
      (∀ p : UnitVector × UnitVector, (e (Quotient.mk oppositeWeightSetoid p)).val.val = outer p.1.val p.2.val) ∧
      ∀ (A : Link) (i j : Fin 2) (h : A.val.val i j ≠ 0),
        e.symm A = Quotient.mk oppositeWeightSetoid (normalizedFactor A i j h)} :=
  letI := spinorQuotientAtlas.charts
  letI := linkAtlas.charts
  ⟨{ toEquiv := linkHomeo.toEquiv
     contMDiff_toFun := linkHomeo_smooth.1
     contMDiff_invFun := linkHomeo_smooth.2 }, fun _ => rfl, fun A i j h => by
    apply linkHomeo.injective
    show linkHomeo (linkHomeo.symm A) = _
    rw [linkHomeo.apply_symm_apply, linkHomeo_apply]
    exact (outerLink_normalizedFactor A i j h).symm⟩

end LinkFactor

section ImmersionTools

variable {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  {H₁ H₂ H₃ H₄ : Type} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  [TopologicalSpace H₄]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃}
  {I₄ : ModelWithCorners ℝ E₄ H₄}
  {M₁ M₂ M₃ M₄ : Type} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [TopologicalSpace M₄]
  [ChartedSpace H₄ M₄]

/-- A map whose composite with a differentiable map has injective differential has injective
differential. -/
theorem mfderiv_injective_of_comp {f : M₁ → M₂} {g : M₂ → M₃} {h : M₁ → M₃} {x : M₁}
    (hf : MDifferentiableAt I₁ I₂ f x) (hg : MDifferentiableAt I₂ I₃ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] h) (hh : Injective (mfderiv I₁ I₃ h x)) :
    Injective (mfderiv I₁ I₂ f x) := by
  have e : ∀ v, mfderiv I₁ I₃ h x v = mfderiv I₂ I₃ g (f x) (mfderiv I₁ I₂ f x v) := fun v => by
    have := DFunLike.congr_fun (mfderiv_comp x hg hf) v
    rw [he.mfderiv_eq] at this
    exact this
  intro v w hvw
  apply hh
  rw [e, e, hvw]

/-- A map with a differentiable left inverse near a point has injective differential. -/
theorem mfderiv_injective_of_leftInverse {f : M₁ → M₂} {g : M₂ → M₁} {x : M₁}
    (hf : MDifferentiableAt I₁ I₂ f x) (hg : MDifferentiableAt I₂ I₁ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : Injective (mfderiv I₁ I₂ f x) := by
  refine mfderiv_injective_of_comp hf hg he ?_
  rw [mfderiv_id]
  exact fun _ _ h => h

/-- Differentials of product maps into a product of vector spaces. -/
theorem mfderiv_prodMap_injective {f₁ : M₁ → E₃} {f₂ : M₂ → E₄} {x : M₁ × M₂}
    (h₁ : MDifferentiableAt I₁ 𝓘(ℝ, E₃) f₁ x.1) (h₂ : MDifferentiableAt I₂ 𝓘(ℝ, E₄) f₂ x.2)
    (i₁ : Injective (mfderiv I₁ 𝓘(ℝ, E₃) f₁ x.1)) (i₂ : Injective (mfderiv I₂ 𝓘(ℝ, E₄) f₂ x.2)) :
    Injective (mfderiv (I₁.prod I₂) 𝓘(ℝ, E₃ × E₄) (fun y => (f₁ y.1, f₂ y.2)) x) := by
  have hm : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, E₃ × E₄) (fun y => (f₁ y.1, f₂ y.2)) x :=
    (h₁.comp x mdifferentiableAt_fst).prodMk_space (h₂.comp x mdifferentiableAt_snd)
  have hfst : MDifferentiableAt 𝓘(ℝ, E₃ × E₄) 𝓘(ℝ, E₃) Prod.fst (f₁ x.1, f₂ x.2) :=
    (contDiff_fst (𝕜 := ℝ) (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
  have hsnd : MDifferentiableAt 𝓘(ℝ, E₃ × E₄) 𝓘(ℝ, E₄) Prod.snd (f₁ x.1, f₂ x.2) :=
    (contDiff_snd (𝕜 := ℝ) (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
  have e₁ := mfderiv_comp x hfst hm
  have e₁' := mfderiv_comp x h₁ (mdifferentiableAt_fst (I := I₁) (I' := I₂) (x := x))
  have e₂ := mfderiv_comp x hsnd hm
  have e₂' := mfderiv_comp x h₂ (mdifferentiableAt_snd (I := I₁) (I' := I₂) (x := x))
  have c₁ : Prod.fst ∘ (fun y : M₁ × M₂ => (f₁ y.1, f₂ y.2)) = f₁ ∘ Prod.fst := rfl
  have c₂ : Prod.snd ∘ (fun y : M₁ × M₂ => (f₁ y.1, f₂ y.2)) = f₂ ∘ Prod.snd := rfl
  have d₁ : mfderiv 𝓘(ℝ, E₃ × E₄) 𝓘(ℝ, E₃) Prod.fst (f₁ x.1, f₂ x.2) = ContinuousLinearMap.fst ℝ E₃ E₄ := by
    rw [mfderiv_eq_fderiv, fderiv_fst]
  have d₂ : mfderiv 𝓘(ℝ, E₃ × E₄) 𝓘(ℝ, E₄) Prod.snd (f₁ x.1, f₂ x.2) = ContinuousLinearMap.snd ℝ E₃ E₄ := by
    rw [mfderiv_eq_fderiv, fderiv_snd]
  rw [c₁, e₁', mfderiv_fst, d₁] at e₁
  rw [c₂, e₂', mfderiv_snd, d₂] at e₂
  intro v w hvw
  have a₁ := DFunLike.congr_fun e₁ v
  have b₁ := DFunLike.congr_fun e₁ w
  have a₂ := DFunLike.congr_fun e₂ v
  have b₂ := DFunLike.congr_fun e₂ w
  refine Prod.ext (i₁ ?_) (i₂ ?_)
  · have := a₁.trans ((congrArg Prod.fst hvw).trans b₁.symm)
    exact this
  · have := a₂.trans ((congrArg Prod.snd hvw).trans b₂.symm)
    exact this

end ImmersionTools

section SphereInclusion

variable {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₁ H₂ H₃ : Type} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₁ M₂ M₃ : Type} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]

theorem mfderiv_comp_injective {f : M₁ → M₂} {g : M₂ → M₃} {x : M₁}
    (hf : MDifferentiableAt I₁ I₂ f x) (hg : MDifferentiableAt I₂ I₃ g (f x))
    (i₁ : Injective (mfderiv I₁ I₂ f x)) (i₂ : Injective (mfderiv I₂ I₃ g (f x))) :
    Injective (mfderiv I₁ I₃ (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact i₂.comp i₁

end SphereInclusion

section SphereInclusion'

local instance factFinrankThree : Fact (Module.finrank ℝ (RModel 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance factFinrankFour : Fact (Module.finrank ℝ (RModel 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem sphere_coe_mfderiv_injective {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] (v : Metric.sphere (0 : E) 1) :
    Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : Metric.sphere (0 : E) 1 → E) v) := by
  convert! injective_mvfderiv_subtypeVal_sphere v

/-- `ℝ³ → ℍ`, `v ↦ v₀ i + v₁ j + v₂ k`. -/
def imaginaryEmbed (v : RModel 3) : Quaternion ℝ := Quaternion.linearIsometryEquivTuple.symm !₂[0, v 0, v 1, v 2]

theorem contDiff_imaginaryEmbed : ContDiff ℝ ∞ imaginaryEmbed := by
  refine Quaternion.linearIsometryEquivTuple.symm.contDiff.comp (contDiff_piLp' 2 fun k => ?_)
  fin_cases k
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- `ℍ → ℝ³`, the imaginary coordinates. -/
def imaginaryCoords (q : Quaternion ℝ) : RModel 3 := !₂[q.imI, q.imJ, q.imK]

theorem contDiff_imaginaryCoords : ContDiff ℝ ∞ imaginaryCoords := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k
  · exact contDiff_qimI
  · exact contDiff_qimJ
  · exact contDiff_qimK

theorem imaginaryUnit_val_eq :
    (Subtype.val : ImaginaryUnit → Quaternion ℝ) =
      imaginaryEmbed ∘ Subtype.val ∘ sphereTwoCoordinateHomeomorph := by
  funext x
  exact (congrArg Subtype.val (sphereTwoCoordinateHomeomorph.symm_apply_apply x)).symm

theorem quaternionUnit_val_eq :
    (Subtype.val : QuaternionUnit → Quaternion ℝ) =
      Quaternion.linearIsometryEquivTuple.symm ∘ Subtype.val ∘ sphereThreeCoordinateHomeomorph := by
  funext x
  exact (congrArg Subtype.val (sphereThreeCoordinateHomeomorph.symm_apply_apply x)).symm

theorem imaginaryUnit_val_smooth :
    letI := imaginaryUnitAtlas.charts
    ContMDiff 𝓘(ℝ, RModel 2) 𝓘(ℝ, Quaternion ℝ) ∞ (Subtype.val : ImaginaryUnit → Quaternion ℝ) := by
  let := imaginaryUnitAtlas.charts
  rw [imaginaryUnit_val_eq]
  exact contDiff_imaginaryEmbed.contMDiff.comp ((contMDiff_coe_sphere (E := RModel 3) (n := 2)).comp quaternionSphereAtlases_spec.2.2.1)

theorem quaternionUnit_val_smooth :
    letI := quaternionUnitAtlas.charts
    ContMDiff 𝓘(ℝ, RModel 3) 𝓘(ℝ, Quaternion ℝ) ∞ (Subtype.val : QuaternionUnit → Quaternion ℝ) := by
  let := quaternionUnitAtlas.charts
  rw [quaternionUnit_val_eq]
  exact Quaternion.linearIsometryEquivTuple.symm.contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (E := RModel 4) (n := 3)).comp quaternionSphereAtlases_spec.2.2.2.2.1)

theorem imaginaryUnit_val_injective (x : ImaginaryUnit) :
    letI := imaginaryUnitAtlas.charts
    Injective (mfderiv 𝓘(ℝ, RModel 2) 𝓘(ℝ, Quaternion ℝ) (Subtype.val : ImaginaryUnit → Quaternion ℝ) x) := by
  let := imaginaryUnitAtlas.charts
  have hφ := quaternionSphereAtlases_spec.2.2.1
  have hφ' := quaternionSphereAtlases_spec.2.2.2.1
  have i1 : Injective (mfderiv 𝓘(ℝ, RModel 2) 𝓘(ℝ, RModel 2) sphereTwoCoordinateHomeomorph x) :=
    mfderiv_injective_of_leftInverse ((hφ x).mdifferentiableAt (by simp))
      ((hφ' _).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y => sphereTwoCoordinateHomeomorph.symm_apply_apply y)
  have i2 := mfderiv_comp_injective ((hφ x).mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (E := RModel 3) (n := 2) (m := ∞) _).mdifferentiableAt (by simp)) i1
    (sphere_coe_mfderiv_injective (E := RModel 3) (n := 2) (sphereTwoCoordinateHomeomorph x))
  refine mfderiv_injective_of_comp ((imaginaryUnit_val_smooth x).mdifferentiableAt (by simp))
    (contDiff_imaginaryCoords.contMDiff.mdifferentiableAt (by simp)) ?_ i2
  refine Filter.Eventually.of_forall fun y => ?_
  rfl

theorem quaternionUnit_val_injective (x : QuaternionUnit) :
    letI := quaternionUnitAtlas.charts
    Injective (mfderiv 𝓘(ℝ, RModel 3) 𝓘(ℝ, Quaternion ℝ) (Subtype.val : QuaternionUnit → Quaternion ℝ) x) := by
  let := quaternionUnitAtlas.charts
  have hφ := quaternionSphereAtlases_spec.2.2.2.2.1
  have hφ' := quaternionSphereAtlases_spec.2.2.2.2.2
  have i1 : Injective (mfderiv 𝓘(ℝ, RModel 3) 𝓘(ℝ, RModel 3) sphereThreeCoordinateHomeomorph x) :=
    mfderiv_injective_of_leftInverse ((hφ x).mdifferentiableAt (by simp))
      ((hφ' _).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y => sphereThreeCoordinateHomeomorph.symm_apply_apply y)
  have i2 := mfderiv_comp_injective ((hφ x).mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (E := RModel 4) (n := 3) (m := ∞) _).mdifferentiableAt (by simp)) i1
    (sphere_coe_mfderiv_injective (E := RModel 4) (n := 3) (sphereThreeCoordinateHomeomorph x))
  refine mfderiv_injective_of_comp ((quaternionUnit_val_smooth x).mdifferentiableAt (by simp))
    ((Quaternion.linearIsometryEquivTuple.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) ?_ i2
  refine Filter.Eventually.of_forall fun y => ?_
  rfl

/-- `S² × S³ ⊂ ℍ × ℍ`. -/
def sphereProductInclusion (y : ImaginaryUnit × QuaternionUnit) : Quaternion ℝ × Quaternion ℝ :=
  (y.1.val, y.2.val)

theorem sphereProductInclusion_smooth :
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ, RModel 2 × RModel 3) 𝓘(ℝ, Quaternion ℝ × Quaternion ℝ) ∞ sphereProductInclusion := by
  let := sphereProductAtlas.charts
  have h := (letI := imaginaryUnitAtlas.charts; letI := quaternionUnitAtlas.charts
    (imaginaryUnit_val_smooth.comp contMDiff_fst).prodMk_space (quaternionUnit_val_smooth.comp contMDiff_snd))
  rw [modelWithCornersSelf_prod]
  exact h

theorem sphereProductInclusion_injective (y : ImaginaryUnit × QuaternionUnit) :
    letI := sphereProductAtlas.charts
    Injective (mfderiv 𝓘(ℝ, RModel 2 × RModel 3) 𝓘(ℝ, Quaternion ℝ × Quaternion ℝ)
      sphereProductInclusion y) := by
  let := sphereProductAtlas.charts
  have h := (letI := imaginaryUnitAtlas.charts; letI := quaternionUnitAtlas.charts
    mfderiv_prodMap_injective (x := y) ((imaginaryUnit_val_smooth _).mdifferentiableAt (by simp))
    ((quaternionUnit_val_smooth _).mdifferentiableAt (by simp))
    (imaginaryUnit_val_injective _) (quaternionUnit_val_injective _))
  rw [modelWithCornersSelf_prod]
  exact h

end SphereInclusion'

section NodePunctureSmooth

attribute [local instance] matSelfCharted

theorem nodePuncture_realManifold :
    letI := puncturedNodeAtlas.charts
    IsManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ nodePuncture := by
  let := puncturedNodeAtlas.charts
  have := puncturedNodeAtlas.manifold
  exact isManifold_real_of_complex

theorem nodePuncture_entry_smooth (i j : Fin 2) :
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℂ) ∞ (fun A : nodePuncture => A.val.val i j) := by
  let := puncturedNodeAtlas.charts
  have := puncturedNodeAtlas.manifold
  have h : ContMDiff 𝓘(ℂ, Mat) 𝓘(ℂ, ℂ) 1 (fun A : Mat => A i j) := (entryCLM i j).contMDiff
  have h1 := contMDiff_infty_of_one (h.comp puncturedNode_matrix_holomorphic)
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h1 x)

theorem nodePuncture_entries_smooth :
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun A : nodePuncture => (fun i j => A.val.val i j : Fin 2 → Fin 2 → ℂ)) := by
  let := puncturedNodeAtlas.charts
  exact contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => nodePuncture_entry_smooth i j

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

theorem puncturedColumnInverse_symm_smooth :
    letI := columnAtlas.charts
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ puncturedColumnInverse.val.symm := by
  let := columnAtlas.charts
  let := puncturedNodeAtlas.charts
  have := columnAtlas.manifold
  have := puncturedNodeAtlas.manifold
  have h := contMDiff_infty_of_one puncturedColumnInverse_bihol.2
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h x)

theorem nodePuncture_contMDiffAt_of_column {F : X → nodePuncture} {g : X → Fin 3 → ℂ} {x : X}
    (c : (Fin 3 → ℂ) → ColumnIncidence)
    (hc : Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts c)
    (hg : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞ g x)
    (heq : ∀ᶠ y in 𝓝 x, (F y).val = (c (g y)).val.1) :
    letI := puncturedNodeAtlas.charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞ F x := by
  let := columnAtlas.charts
  let := puncturedNodeAtlas.charts
  have := columnAtlas.manifold
  set e := puncturedColumnInverse.val
  have hF : F = e.symm ∘ (e ∘ F) := by funext y; simp
  have hcs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ c := by
    have h := contMDiff_infty_of_one hc
    exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h x)
  have hmem : ∀ y, (F y).val = (c (g y)).val.1 → c (g y) ∈ columnPuncture := fun y hy => by
    show (c (g y)).val.1.val ≠ 0
    rw [← hy]; exact (F y).property
  have hval : ∀ᶠ y in 𝓝 x, ((e ∘ F) y : ColumnIncidence) = c (g y) := by
    filter_upwards [heq] with y hy
    have : e (F y) = ⟨c (g y), hmem y hy⟩ := by
      apply e.symm.injective
      rw [e.symm_apply_apply, puncturedColumnInverse.property.2]
      exact Subtype.ext hy
    exact congrArg Subtype.val this
  have h2 : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞ (e ∘ F) x := by
    rw [real_contMDiffAt_into_open]
    exact ((hcs (g x)).comp x hg).congr_of_eventuallyEq hval
  rw [hF]
  exact (puncturedColumnInverse_symm_smooth _).comp x h2

end NodePunctureSmooth

section LinkSmooth

/-- The pair of vectors over a point of `ℍ × ℍ` in the `i`-th chart. -/
def pairAmbient (i : Fin 2) (q : Quaternion ℝ × Quaternion ℝ) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (leftVec (sliceLift i q.1), rightVec ((sliceLift i q.1)⁻¹ * q.2))

theorem contDiffAt_pairAmbient (i : Fin 2) {q : Quaternion ℝ × Quaternion ℝ} (hx : q.1 ≠ slicePole i)
    (h0 : q.1.re = 0) (h1 : ‖q.1‖ = 1) : ContDiffAt ℝ ∞ (pairAmbient i) q := by
  have hl : ContDiffAt ℝ ∞ (fun q : Quaternion ℝ × Quaternion ℝ => sliceLift i q.1) q :=
    (contDiffAt_sliceLift i hx h0 h1).comp q contDiffAt_fst
  have hne : sliceLift i q.1 ≠ 0 := unit_ne_zero (sliceLift_spec i ⟨q.1, h0, h1⟩ hx).1
  have hinv : ContDiffAt ℝ ∞ (fun q : Quaternion ℝ × Quaternion ℝ => (sliceLift i q.1)⁻¹) q :=
    (contDiffAt_qinv hne).comp q hl
  exact (contDiff_leftVec.contDiffAt.comp q hl).prodMk
    (contDiff_rightVec.contDiffAt.comp q (hinv.mul contDiffAt_snd))

theorem pairAmbient_ne_zero (i : Fin 2) (y : ImaginaryUnit × QuaternionUnit) (hy : y.1.val ≠ slicePole i) :
    (pairAmbient i (sphereProductInclusion y)).1 i ≠ 0 := by
  intro h
  have := (sliceLift_spec i y.1 hy).2.2.2
  have h' : (leftVec (sliceLift i y.1.val) i).re = 0 := by
    have := congrArg Complex.re h; exact this
  linarith

/-- Coordinates of the column chart through `s lᵀ`. -/
def columnCoords (i : Fin 2) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : Fin 3 → ℂ :=
  if i = 0 then ![p.1 1 / p.1 0, p.1 0 * p.2 0, p.1 0 * p.2 1]
  else ![p.1 0 / p.1 1, p.1 1 * p.2 0, p.1 1 * p.2 1]

/-- The `i`-th column chart. -/
def columnChart (i : Fin 2) : (Fin 3 → ℂ) → ColumnIncidence := if i = 0 then columnNorth else columnSouth

theorem columnChart_hol (i : Fin 2) :
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) columnAtlas.charts (columnChart i) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact columnNorth_holomorphic
  · exact columnSouth_holomorphic

theorem columnChart_outer (i : Fin 2) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) (h : p.1 i ≠ 0) :
    (columnChart i (columnCoords i p)).val.1.val = outer p.1 p.2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · show columnMatrix₀ _ = _
    funext a b
    fin_cases a <;> fin_cases b <;> simp [columnMatrix₀, columnCoords, outer] <;> field_simp
  · show columnMatrix₁ _ = _
    funext a b
    fin_cases a <;> fin_cases b <;> simp [columnMatrix₁, columnCoords, outer] <;> field_simp

theorem contDiffAt_complex_inv {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) z :=
  contDiffAt_inv ℝ hz

theorem contDiffAt_columnCoords (i : Fin 2) {p : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (h : p.1 i ≠ 0) :
    ContDiffAt ℝ ∞ (columnCoords i) p := by
  have c1 : ∀ k, ContDiff ℝ ∞ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.1 k) := fun k =>
    (contDiff_apply ℝ ℂ k).comp contDiff_fst
  have c2 : ∀ k, ContDiff ℝ ∞ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.2 k) := fun k =>
    (contDiff_apply ℝ ℂ k).comp contDiff_snd
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have e : columnCoords 0 = fun p => ![p.1 1 / p.1 0, p.1 0 * p.2 0, p.1 0 * p.2 1] :=
      funext fun _ => if_pos rfl
    rw [e]
    refine contDiffAt_pi.2 fun m => ?_
    fin_cases m
    · simp only [div_eq_mul_inv]
      exact (c1 1).contDiffAt.mul ((contDiffAt_complex_inv h).comp p (c1 0).contDiffAt)
    · exact ((c1 0).mul (c2 0)).contDiffAt
    · exact ((c1 0).mul (c2 1)).contDiffAt
  · have e : columnCoords 1 = fun p => ![p.1 0 / p.1 1, p.1 1 * p.2 0, p.1 1 * p.2 1] :=
      funext fun _ => if_neg (by decide)
    rw [e]
    refine contDiffAt_pi.2 fun m => ?_
    fin_cases m
    · simp only [div_eq_mul_inv]
      exact (c1 0).contDiffAt.mul ((contDiffAt_complex_inv h).comp p (c1 1).contDiffAt)
    · exact ((c1 1).mul (c2 0)).contDiffAt
    · exact ((c1 1).mul (c2 1)).contDiffAt

/-- The point of the node over a point of `S² × S³`. -/
def linkPoint (y : ImaginaryUnit × QuaternionUnit) : nodePuncture :=
  linkInclusion (linkHomeo (quaternionLinkHomeo.symm y))

theorem quaternionLinkHomeo_symm_slice (i : Fin 2) (y : ImaginaryUnit × QuaternionUnit)
    (hy : y.1.val ≠ slicePole i) :
    quaternionLinkHomeo.symm y = sliceInclusion i (sliceSection i y hy) := by
  apply quaternionLinkHomeo.injective
  rw [quaternionLinkHomeo.apply_symm_apply, quaternionLinkHomeo_apply, quaternionLink_sliceSection]

theorem linkPoint_val (i : Fin 2) (y : ImaginaryUnit × QuaternionUnit) (hy : y.1.val ≠ slicePole i) :
    (linkPoint y).val.val =
      outer (pairAmbient i (sphereProductInclusion y)).1 (pairAmbient i (sphereProductInclusion y)).2 := by
  rw [linkPoint, quaternionLinkHomeo_symm_slice i y hy]
  rfl

theorem exists_off_pole (x : ImaginaryUnit) : ∃ i : Fin 2, x.val ≠ slicePole i := by
  by_cases h : x.val = -qi
  · refine ⟨1, ?_⟩
    show x.val ≠ qi
    rw [h]; intro h'; have := congrArg (·.imI) h'; simp at this; linarith
  · exact ⟨0, h⟩

theorem isOpen_offPole (i : Fin 2) : IsOpen {y : ImaginaryUnit × QuaternionUnit | y.1.val ≠ slicePole i} :=
  isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)

theorem linkPoint_smooth :
    letI := sphereProductAtlas.charts
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℝ, RModel 2 × RModel 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ linkPoint := by
  let := sphereProductAtlas.charts
  let := puncturedNodeAtlas.charts
  intro y
  obtain ⟨i, hy⟩ := exists_off_pole y.1
  have hne := pairAmbient_ne_zero i y hy
  have hg : ContMDiffAt 𝓘(ℝ, RModel 2 × RModel 3) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (columnCoords i ∘ pairAmbient i ∘ sphereProductInclusion) y :=
    ((contDiffAt_columnCoords i hne).comp _ (contDiffAt_pairAmbient i hy y.1.property.1
      y.1.property.2)).comp_contMDiffAt (sphereProductInclusion_smooth y)
  refine nodePuncture_contMDiffAt_of_column (columnChart i) (columnChart_hol i) hg ?_
  filter_upwards [(isOpen_offPole i).mem_nhds hy] with y' hy'
  apply Subtype.ext
  rw [linkPoint_val i y' hy']
  exact (columnChart_outer i _ (pairAmbient_ne_zero i y' hy')).symm

end LinkSmooth

section LinkImmersion

theorem contDiffAt_linkRetraction (i j : Fin 2) {A : Fin 2 → Fin 2 → ℂ} (h : A i j ≠ 0) :
    ContDiffAt ℝ ∞ (linkRetraction i j) A := by
  have hcol : ContDiff ℝ ∞ (fun A : Fin 2 → Fin 2 → ℂ => fun k => A k j) :=
    contDiff_pi.2 fun k => contDiff_apply_apply ℝ ℂ k j
  have hL : ContDiff ℝ ∞ (fun A : Fin 2 → Fin 2 → ℂ => leftQuaternion fun k => A k j) :=
    contDiff_leftQuaternion.comp hcol
  have hL0 : leftQuaternion (fun k => A k j) ≠ 0 := by
    intro h0
    have : (fun k => A k j) = 0 := leftQuaternion_injective (h0.trans (by
      ext <;> simp [leftQuaternion]))
    exact h (congrFun this i)
  have hrow : ContDiffAt ℝ ∞ (fun A : Fin 2 → Fin 2 → ℂ => fun k => A i k / A i j) A := by
    refine contDiffAt_pi.2 fun k => ?_
    simp only [div_eq_mul_inv]
    exact (contDiff_apply_apply ℝ ℂ i k).contDiffAt.mul
      ((contDiffAt_complex_inv h).comp A (contDiff_apply_apply ℝ ℂ i j).contDiffAt)
  have hinv := (contDiffAt_qinv hL0).comp A hL.contDiffAt
  exact ((hL.contDiffAt.mul contDiffAt_const).mul hinv).prodMk
    (hL.contDiffAt.mul (contDiff_rightQuaternion.contDiffAt.comp A hrow))

theorem linkPoint_outer (y : ImaginaryUnit × QuaternionUnit) :
    (linkPoint y).val.val = outer (quaternionLinkHomeo.symm y).out.1.val (quaternionLinkHomeo.symm y).out.2.val := by
  have e : quaternionLinkHomeo.symm y = Quotient.mk _ (quaternionLinkHomeo.symm y).out :=
    (Quotient.out_eq _).symm
  rw [linkPoint]
  conv_lhs => rw [e]
  rfl

theorem linkRetraction_linkPoint (i j : Fin 2) (y : ImaginaryUnit × QuaternionUnit)
    (h : (linkPoint y).val.val i j ≠ 0) :
    linkRetraction i j (linkPoint y).val.val = sphereProductInclusion y := by
  set p := (quaternionLinkHomeo.symm y).out
  have hp : quaternionLink (Quotient.mk _ p) = y := by
    rw [Quotient.out_eq, ← quaternionLinkHomeo_apply, quaternionLinkHomeo.apply_symm_apply]
  rw [linkPoint_outer] at h ⊢
  rw [linkRetraction_outer i j p h, ← hp]
  rfl

theorem linkPoint_injective (y : ImaginaryUnit × QuaternionUnit) :
    letI := sphereProductAtlas.charts
    letI := puncturedNodeAtlas.charts
    Injective (mfderiv 𝓘(ℝ, RModel 2 × RModel 3) 𝓘(ℝ, Fin 3 → ℂ) linkPoint y) := by
  let := sphereProductAtlas.charts
  let := puncturedNodeAtlas.charts
  have := nodePuncture_realManifold
  obtain ⟨i, j, hij⟩ := exists_matEntry_ne_zero (linkPoint y).property
  have hent : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun A : nodePuncture => (fun i j => A.val.val i j : Fin 2 → Fin 2 → ℂ)) :=
    nodePuncture_entries_smooth
  have hg : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Quaternion ℝ × Quaternion ℝ)
      (fun A : nodePuncture => linkRetraction i j (fun i j => A.val.val i j)) (linkPoint y) :=
    ((contDiffAt_linkRetraction i j hij).comp_contMDiffAt
      (f := fun A : nodePuncture => (fun i j => A.val.val i j : Fin 2 → Fin 2 → ℂ)) (hent _)).mdifferentiableAt (by simp)
  have hO : IsOpen {y' : ImaginaryUnit × QuaternionUnit | (linkPoint y').val.val i j ≠ 0} :=
    isOpen_ne.preimage ((nodePuncture_entry_smooth i j).continuous.comp linkPoint_smooth.continuous)
  refine mfderiv_injective_of_comp ((linkPoint_smooth y).mdifferentiableAt (by simp)) hg ?_
    (sphereProductInclusion_injective y)
  filter_upwards [hO.mem_nhds hij] with y' hy'
  exact linkRetraction_linkPoint i j y' hy'

end LinkImmersion

section RegularLevel

theorem mat_norm_sq (A : Mat) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hX : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2:ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

theorem nodePuncture_normSq_smooth :
    letI := puncturedNodeAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ (fun A : nodePuncture => ‖A.val.val‖^2) := by
  let := puncturedNodeAtlas.charts
  have h : ContDiff ℝ ∞ (fun B : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, ‖B i j‖ ^ 2) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_norm_sq ℝ).comp (contDiff_apply_apply ℝ ℂ i j)
  have e : (fun A : nodePuncture => ‖A.val.val‖^2) =
      (fun B : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, ‖B i j‖ ^ 2) ∘
        (fun A : nodePuncture => (fun i j => A.val.val i j : Fin 2 → Fin 2 → ℂ)) := by
    funext A; exact mat_norm_sq _
  rw [e]
  exact h.comp_contMDiff nodePuncture_entries_smooth

theorem outer_smul_right (r : ℂ) (s l : Fin 2 → ℂ) : outer s (r • l) = r • outer s l := by
  funext a b; simp only [outer, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The radial curve `t ↦ eᵗ A` through a point of the node. -/
def radialCurve (A : nodePuncture) (t : ℝ) : nodePuncture :=
  ⟨⟨(Real.exp t : ℂ) • A.val.val, by rw [Matrix.det_smul, A.val.property, mul_zero]⟩, by
    show (Real.exp t : ℂ) • A.val.val ≠ 0
    exact smul_ne_zero (by exact_mod_cast (Real.exp_pos t).ne') A.property⟩

theorem radialCurve_zero (A : nodePuncture) : radialCurve A 0 = A := by
  apply Subtype.ext; apply Subtype.ext
  simp [radialCurve]

theorem radialCurve_smooth (y : ImaginaryUnit × QuaternionUnit) :
    letI := puncturedNodeAtlas.charts
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (radialCurve (linkPoint y)) 0 := by
  let := puncturedNodeAtlas.charts
  obtain ⟨i, hy⟩ := exists_off_pole y.1
  set p := pairAmbient i (sphereProductInclusion y)
  have hne : p.1 i ≠ 0 := pairAmbient_ne_zero i y hy
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (p.1, (Real.exp t : ℂ) • p.2)) :=
    contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).smul contDiff_const)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (columnCoords i ∘ fun t : ℝ => (p.1, (Real.exp t : ℂ) • p.2)) 0 :=
    ((contDiffAt_columnCoords i (p := (p.1, ((Real.exp 0 : ℝ) : ℂ) • p.2)) hne).comp (0 : ℝ)
      hc.contDiffAt).contMDiffAt
  refine nodePuncture_contMDiffAt_of_column (columnChart i) (columnChart_hol i) hg ?_
  refine Filter.Eventually.of_forall fun t => Subtype.ext ?_
  show (Real.exp t : ℂ) • (linkPoint y).val.val = _
  rw [Function.comp_apply, columnChart_outer i (p.1, ((Real.exp t : ℝ) : ℂ) • p.2) hne, linkPoint_val i y hy,
    outer_smul_right]

theorem normSq_radialCurve (x : Link) (t : ℝ) :
    ‖(radialCurve (linkInclusion x) t).val.val‖ ^ 2 = Real.exp t ^ 2 := by
  show ‖(Real.exp t : ℂ) • x.val.val‖ ^ 2 = _
  rw [norm_smul, x.property, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]

end RegularLevel

section RegularLevelMain

theorem linkSphere_smooth :
    letI := linkAtlas.charts
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) ∞ (fun x : Link => quaternionLinkHomeo (linkHomeo.symm x)) ∧
    ContMDiff 𝓘(ℝ,RModel 2 × RModel 3) 𝓘(ℝ,RModel 5) ∞
      (fun y => linkHomeo (quaternionLinkHomeo.symm y)) := by
  let := spinorQuotientAtlas.charts
  let := linkAtlas.charts
  let := sphereProductAtlas.charts
  exact ⟨quaternionLinkHomeo_smooth.1.comp linkHomeo_smooth.2,
    linkHomeo_smooth.1.comp quaternionLinkHomeo_smooth.2⟩

theorem linkInclusion_eq :
    linkInclusion = linkPoint ∘ (fun x : Link => quaternionLinkHomeo (linkHomeo.symm x)) := by
  funext x
  simp [linkPoint]

theorem finrank_threeC : Module.finrank ℝ (Fin 3 → ℂ) = 6 := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp

theorem link_regularLevel :
    letI := linkAtlas.charts
    letI := puncturedNodeAtlas.charts
    CompactSpace Link ∧ IsEmbedding linkInclusion ∧
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) ∞ linkInclusion ∧
    (∀ x, Injective (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x)) ∧
    (∀ x, LinearMap.range (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℝ)
        (fun A : nodePuncture => ‖A.val.val‖^2) (linkInclusion x)).toLinearMap) := by
  let := spinorQuotientAtlas.charts
  let := linkAtlas.charts
  let := sphereProductAtlas.charts
  let := puncturedNodeAtlas.charts
  have := nodePuncture_realManifold
  have hD := linkSphere_smooth
  have hsm : ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) ∞ linkInclusion := by
    rw [linkInclusion_eq]; exact linkPoint_smooth.comp hD.1
  have hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x) := by
    intro x
    rw [linkInclusion_eq]
    refine mfderiv_comp_injective ((hD.1 x).mdifferentiableAt (by simp))
      ((linkPoint_smooth _).mdifferentiableAt (by simp)) ?_ (linkPoint_injective _)
    refine mfderiv_injective_of_leftInverse ((hD.1 x).mdifferentiableAt (by simp))
      ((hD.2 _).mdifferentiableAt (by simp)) (Filter.Eventually.of_forall fun x' => ?_)
    simp
  refine ⟨linkHomeo.compactSpace, ?_, hsm, hinj, fun x => ?_⟩
  · exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 Topology.IsEmbedding.subtypeVal
  · set N := fun A : nodePuncture => ‖A.val.val‖^2
    have hN := nodePuncture_normSq_smooth
    have hNd : ∀ A, MDifferentiableAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℝ) N A := fun A =>
      (hN A).mdifferentiableAt (by simp)
    have hιd : MDifferentiableAt 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x :=
      (hsm x).mdifferentiableAt (by simp)
    have hzero : ∀ v, mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℝ) N (linkInclusion x)
        (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x v) = 0 := by
      intro v
      have e := DFunLike.congr_fun (mfderiv_comp x (hNd (linkInclusion x)) hιd) v
      have hc : N ∘ linkInclusion = fun _ => (1 : ℝ) := by
        funext x'; show ‖x'.val.val‖ ^ 2 = 1; rw [x'.property, one_pow]
      rw [hc, mfderiv_const] at e
      exact e.symm
    -- a radial vector
    set y := quaternionLinkHomeo (linkHomeo.symm x)
    have hA : linkInclusion x = linkPoint y := congrFun linkInclusion_eq x
    have hrc := radialCurve_smooth y
    have hrcd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℂ) (radialCurve (linkPoint y)) 0 :=
      hrc.mdifferentiableAt (by simp)
    have hcurve : N ∘ radialCurve (linkPoint y) = fun t => Real.exp t ^ 2 := by
      funext t; exact normSq_radialCurve (linkHomeo (quaternionLinkHomeo.symm y)) t
    have hder : HasDerivAt (fun t => Real.exp t ^ 2) 2 0 := by
      have h := (hasDerivAt_pow 2 (Real.exp 0)).comp (0 : ℝ) (Real.hasDerivAt_exp 0)
      simp only [Real.exp_zero] at h
      norm_num at h
      exact h
    have h2 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (hNd _) hrcd) 1
    rw [hcurve, mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv] at h2
    let dN : (Fin 3 → ℂ) →L[ℝ] ℝ := by exact mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℝ) N (linkInclusion x)
    let dι : RModel 5 →L[ℝ] (Fin 3 → ℂ) := by exact mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,Fin 3 → ℂ) linkInclusion x
    let w : Fin 3 → ℂ := by exact mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℂ) (radialCurve (linkPoint y)) 0 1
    have hw : dN w = 2 := by
      have key : ∀ B : nodePuncture, B = linkInclusion x →
          (mfderiv 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ℝ) N B : (Fin 3 → ℂ) → ℝ) w = (2 : ℝ) → dN w = 2 := by
        rintro B rfl h; exact h
      refine key (radialCurve (linkPoint y) 0) (by rw [radialCurve_zero, hA]) ?_
      refine h2.symm.trans ?_
      show (1 : ℝ) • (2 : ℝ) = 2
      simp
    show LinearMap.range dι.toLinearMap = LinearMap.ker dN.toLinearMap
    have hle : LinearMap.range dι.toLinearMap ≤ LinearMap.ker dN.toLinearMap := by
      rintro _ ⟨v, rfl⟩
      exact hzero v
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hr : Module.finrank ℝ (LinearMap.range dι.toLinearMap) = 5 := by
      rw [LinearMap.finrank_range_of_inj (f := dι.toLinearMap) (hinj x)]; simp
    have hsurj : LinearMap.range dN.toLinearMap = ⊤ := by
      refine LinearMap.range_eq_top.2 fun r => ⟨(r / 2) • w, ?_⟩
      show dN ((r / 2) • w) = r
      rw [map_smul, hw, smul_eq_mul]; ring
    have hrn := LinearMap.finrank_range_add_finrank_ker dN.toLinearMap
    rw [hsurj, finrank_top, Module.finrank_self, finrank_threeC] at hrn
    rw [hr]; omega

end RegularLevelMain

section SliceCoordinates

/-- A slice in `S² × S³`. -/
def sliceToSphere (i : Fin 2) (p : PositiveSlice i) : ImaginaryUnit × QuaternionUnit :=
  quaternionLinkHomeo (sliceInclusion i p)

theorem sliceToSphere_smooth (i : Fin 2) :
    letI := (positiveSliceAtlas i).charts
    letI := sphereProductAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) ∞ (sliceToSphere i) := by
  let := spinorQuotientAtlas.charts
  let := (positiveSliceAtlas i).charts
  let := sphereProductAtlas.charts
  have h1 : ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞
      (fun p : PositiveSlice i => ((sliceHomeo i p : sliceOpen i) : SpinorQuotient)) :=
    contMDiff_subtype_val.comp (sliceHomeo_smooth i).1
  exact quaternionLinkHomeo_smooth.1.comp h1

theorem sliceToSphere_offPole (i : Fin 2) (p : PositiveSlice i) : (sliceToSphere i p).1.val ≠ slicePole i :=
  (mem_range_sliceInclusion_iff i _).1 ⟨p, rfl⟩

theorem sliceToSphere_injective (i : Fin 2) (p : PositiveSlice i) :
    letI := (positiveSliceAtlas i).charts
    letI := sphereProductAtlas.charts
    Injective (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) (sliceToSphere i) p) := by
  classical
  let := spinorQuotientAtlas.charts
  let := (positiveSliceAtlas i).charts
  let := sphereProductAtlas.charts
  have hmem : ∀ y : ImaginaryUnit × QuaternionUnit, y.1.val ≠ slicePole i →
      quaternionLinkHomeo.symm y ∈ sliceOpen i := fun y hy => by
    show quaternionLinkHomeo.symm y ∈ range (sliceInclusion i)
    rw [mem_range_sliceInclusion_iff, ← quaternionLinkHomeo_apply, quaternionLinkHomeo.apply_symm_apply]
    exact hy
  let τ : ImaginaryUnit × QuaternionUnit → sliceOpen i := fun y =>
    if h : y.1.val ≠ slicePole i then ⟨quaternionLinkHomeo.symm y, hmem y h⟩ else sliceHomeo i p
  have hO := isOpen_offPole i
  have hτ : ContMDiffAt 𝓘(ℝ,RModel 2 × RModel 3) 𝓘(ℝ,RModel 5) ∞ τ (sliceToSphere i p) := by
    rw [real_contMDiffAt_into_open]
    refine (quaternionLinkHomeo_smooth.2 _).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds (sliceToSphere_offPole i p)] with y hy
    simp only [τ, dif_pos hy]
  have hσ : ContMDiffAt 𝓘(ℝ,RModel 2 × RModel 3) 𝓘(ℝ,RModel 5) ∞ ((sliceHomeo i).symm ∘ τ)
      (sliceToSphere i p) := ((sliceHomeo_smooth i).2 _).comp _ hτ
  refine mfderiv_injective_of_leftInverse ((sliceToSphere_smooth i p).mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp)) (Filter.Eventually.of_forall fun p' => ?_)
  have h' := sliceToSphere_offPole i p'
  show (sliceHomeo i).symm (τ (sliceToSphere i p')) = p'
  have : τ (sliceToSphere i p') = sliceHomeo i p' := by
    simp only [τ, dif_pos h']
    apply Subtype.ext
    show quaternionLinkHomeo.symm (quaternionLinkHomeo (sliceInclusion i p')) = sliceInclusion i p'
    rw [quaternionLinkHomeo.symm_apply_apply]
  rw [this, Homeomorph.symm_apply_apply]

theorem slice_coords_eq (i : Fin 2) (p : PositiveSlice i) :
    (p.val.1.val, p.val.2.val) = pairAmbient i (sphereProductInclusion (sliceToSphere i p)) := by
  have := (sliceHomeo i).symm_apply_apply p
  conv_lhs => rw [← this]
  rfl

/-- The map `(s, l) ↦ (u i u⁻¹, u v)` on pairs of vectors. -/
def pairToSphere (q : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : Quaternion ℝ × Quaternion ℝ :=
  (leftQuaternion q.1 * qi * (leftQuaternion q.1)⁻¹, leftQuaternion q.1 * rightQuaternion q.2)

theorem positiveSliceSmoothCoordinates (i : Fin 2) :
    letI := (positiveSliceAtlas i).charts
    (∀ j : Fin 2, ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,ℂ) ∞ (fun p : PositiveSlice i => p.val.1.val j)) ∧
    (∀ j : Fin 2, ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,ℂ) ∞ (fun p : PositiveSlice i => p.val.2.val j)) ∧
    ∀ (p : PositiveSlice i) (v : RModel 5),
      (∀ j : Fin 2, mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,ℂ) (fun p : PositiveSlice i => p.val.1.val j) p v = 0) →
      (∀ j : Fin 2, mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,ℂ) (fun p : PositiveSlice i => p.val.2.val j) p v = 0) →
        v = 0 := by
  let := (positiveSliceAtlas i).charts
  let := sphereProductAtlas.charts
  set C : PositiveSlice i → (Fin 2 → ℂ) × (Fin 2 → ℂ) := fun p => (p.val.1.val, p.val.2.val)
  have hC : ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) ∞ C := by
    intro p
    have hy := sliceToSphere_offPole i p
    have h := (contDiffAt_pairAmbient i hy (sliceToSphere i p).1.property.1
      (sliceToSphere i p).1.property.2).comp_contMDiffAt
      ((sphereProductInclusion_smooth.comp (sliceToSphere_smooth i)) p)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => slice_coords_eq i p')
  have π₁ : ∀ j : Fin 2, (fun p : PositiveSlice i => p.val.1.val j) =
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℂ) (Fin 2 → ℂ))) ∘ C := fun j => rfl
  have π₂ : ∀ j : Fin 2, (fun p : PositiveSlice i => p.val.2.val j) =
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℂ) (Fin 2 → ℂ))) ∘ C := fun j => rfl
  refine ⟨fun j => ?_, fun j => ?_, fun p v h1 h2 => ?_⟩
  · rw [π₁ j]; exact ContinuousLinearMap.contDiff _ |>.comp_contMDiff hC
  · rw [π₂ j]; exact ContinuousLinearMap.contDiff _ |>.comp_contMDiff hC
  · have hCd : MDifferentiableAt 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) C p :=
      (hC p).mdifferentiableAt (by simp)
    have hlin : ∀ (L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℝ] ℂ),
        mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,ℂ) (L ∘ C) p v = L (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) C p v) := by
      intro L
      have e := DFunLike.congr_fun (mfderiv_comp p
        ((L.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero) hCd) v
      refine e.trans ?_
      have hL : mfderiv 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 𝓘(ℝ,ℂ) (⇑L) (C p) = L := by
        rw [mfderiv_eq_fderiv, L.fderiv]
      exact DFunLike.congr_fun hL (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) C p v)
    have hzero : (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) C p v :
        (Fin 2 → ℂ) × (Fin 2 → ℂ)) = 0 := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · exact (hlin ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℂ) (Fin 2 → ℂ)))).symm.trans (h1 j)
      · exact (hlin ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℂ) (Fin 2 → ℂ)))).symm.trans (h2 j)
    have hG : ContDiffAt ℝ ∞ pairToSphere (C p) := by
      have hL : ContDiff ℝ ∞ (fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => leftQuaternion q.1) :=
        contDiff_leftQuaternion.comp contDiff_fst
      have hL0 : leftQuaternion (C p).1 ≠ 0 := unit_ne_zero (leftQuaternion_unit p.val.1)
      exact ((hL.contDiffAt.mul contDiffAt_const).mul ((contDiffAt_qinv hL0).comp (C p) hL.contDiffAt)).prodMk
        (hL.contDiffAt.mul (contDiff_rightQuaternion.comp contDiff_snd).contDiffAt)
    have hGC : pairToSphere ∘ C = sphereProductInclusion ∘ sliceToSphere i := rfl
    have hinj := mfderiv_comp_injective ((sliceToSphere_smooth i p).mdifferentiableAt (by simp))
      ((sphereProductInclusion_smooth _).mdifferentiableAt (by simp)) (sliceToSphere_injective i p)
      (sphereProductInclusion_injective _)
    rw [← hGC] at hinj
    apply hinj
    have e := DFunLike.congr_fun (mfderiv_comp p (hG.contMDiffAt.mdifferentiableAt (by simp)) hCd) v
    refine (e.trans ?_).trans (map_zero _).symm
    show mfderiv 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) 𝓘(ℝ,Quaternion ℝ × Quaternion ℝ) pairToSphere (C p)
      (mfderiv 𝓘(ℝ,RModel 5) 𝓘(ℝ,(Fin 2 → ℂ) × (Fin 2 → ℂ)) C p v) = 0
    rw [hzero]
    exact map_zero _

end SliceCoordinates

section LinkSphereProduct

/-- The link is diffeomorphic to `S² × S³`. -/
def linkSphereProduct :
    letI := spinorQuotientAtlas.charts
    letI := linkAtlas.charts
    letI := sphereProductAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 2 × RModel 3) Link (ImaginaryUnit × QuaternionUnit) ∞ //
      (∀ x, e x = quaternionLink (linkFactorization.val.symm x)) ∧
      ∀ y, e.symm y = linkFactorization.val (quaternionLinkInverse y)} :=
  letI := spinorQuotientAtlas.charts
  letI := linkAtlas.charts
  letI := sphereProductAtlas.charts
  ⟨linkFactorization.val.symm.trans
    { toEquiv := quaternionLinkHomeo.toEquiv
      contMDiff_toFun := quaternionLinkHomeo_smooth.1
      contMDiff_invFun := quaternionLinkHomeo_smooth.2 }, fun _ => rfl, fun _ => rfl⟩

end LinkSphereProduct

end ComplexGeometry.Conifold

namespace ComplexGeometry.Conifold

open Geometry.Toric.A2 ReducedAnalytic CategoryTheory Opposite TopologicalSpace

section DiscBasics

/-- The two resolutions of the node. -/
abbrev Incidence (row : Bool) := match row with | false => ColumnIncidence | true => RowIncidence

/-- The topology of a resolution. -/
abbrev incidenceTopology (row : Bool) : TopologicalSpace (Incidence row) := by
  cases row <;> exact inferInstance
attribute [instance] incidenceTopology

/-- The complex structure of a resolution. -/
abbrev incidenceAtlas (row : Bool) : Atlas (Fin 3 → ℂ) (Incidence row) := match row with | false => columnAtlas | true => rowAtlas

/-- The projection of a resolution onto the node. -/
def incidenceProjection (row : Bool) : Incidence row → Node := match row with | false => columnProjection | true => rowProjection

/-- The line of a point of a resolution. -/
def incidenceLine (row : Bool) : Incidence row → Line := match row with | false => fun p => p.val.2 | true => fun p => p.val.2

/-- The Frobenius norm of the image in the node. -/
def incidenceNorm (row : Bool) (x : Incidence row) : ℝ := ‖(incidenceProjection row x).val‖

theorem range_toLin'_smul_le (c : ℂ) (A : Mat) :
    LinearMap.range (Matrix.toLin' (c • A)) ≤ LinearMap.range (Matrix.toLin' A) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨c • v, ?_⟩
  rw [map_smul, map_smul, LinearMap.smul_apply]

/-- Radial scaling on a resolution. -/
def scaleIncidence (row : Bool) (t : ℝ) (x : Incidence row) : Incidence row := by
  cases row
  · exact ⟨(⟨(t : ℂ) • x.val.1.val,by rw [Matrix.det_smul, x.val.1.property, mul_zero]⟩,x.val.2),
      (range_toLin'_smul_le _ _).trans x.property⟩
  · exact ⟨(⟨(t : ℂ) • x.val.1.val,by rw [Matrix.det_smul, x.val.1.property, mul_zero]⟩,x.val.2),
      by rw [Matrix.transpose_smul]; exact (range_toLin'_smul_le _ _).trans x.property⟩

/-- The point of a resolution over a nonzero matrix. -/
def incidenceInverse (row : Bool) (A : Node) (h : A.val ≠ 0) : Incidence row := by
  cases row
  · exact (puncturedColumnInverse.val ⟨A,h⟩).val
  · exact (puncturedRowInverse.val ⟨A,h⟩).val

/-- The open ball of the node. -/
def nodeBall (r : ℝ) : TopologicalSpace.Opens Node := ⟨{A | ‖A.val‖ < r},
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩

theorem continuous_incidenceProjection (row : Bool) : Continuous (incidenceProjection row) := by
  cases row
  · exact continuous_fst.comp continuous_subtype_val
  · exact continuous_fst.comp continuous_subtype_val

theorem continuous_incidenceNorm (row : Bool) : Continuous (incidenceNorm row) :=
  continuous_norm.comp (continuous_subtype_val.comp (continuous_incidenceProjection row))

/-- The open disc bundle. -/
def openDisc (row : Bool) (r : ℝ) : TopologicalSpace.Opens (Incidence row) := ⟨{x | incidenceNorm row x < r},
  isOpen_lt (continuous_incidenceNorm row) continuous_const⟩

theorem incidenceAtlas_manifold (row : Bool) :
    letI := (incidenceAtlas row).charts
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 (Incidence row) := by
  cases row
  · exact columnAtlas.manifold
  · exact rowAtlas.manifold

/-- The complex structure of the open disc bundle. -/
def openDiscAtlas (row : Bool) (r : ℝ) : Atlas (Fin 3 → ℂ) (openDisc row r) :=
  letI := (incidenceAtlas row).charts
  ⟨inferInstance,by
    have := incidenceAtlas_manifold row
    infer_instance⟩

/-- The closed disc bundle. -/
def closedDisc (row : Bool) (r : ℝ) : Set (Incidence row) := {x | incidenceNorm row x ≤ r}

/-- The boundary sphere bundle. -/
def discBoundary (row : Bool) (r : ℝ) : Set (Incidence row) := {x | incidenceNorm row x = r}

/-- A resolution as the total space of `O(-1) ⊕ O(-1)`. -/
def tautologicalIncidenceHomeomorph (row : Bool) : Incidence row ≃ₜ TautologicalSum := by
  cases row
  · exact incidenceComparison.val.symm.trans twoChartTotalSpace
  · exact rowTotalSpaceComparison.val

end DiscBasics

section Shrinking

theorem properMetricShrinking {X : Type u} [TopologicalSpace X]
    {Y : Type v} [MetricSpace Y] (f : X → Y) (hf : IsProperMap f)
    (y : Y) (W : Set X) (hW : IsOpen W) (h : f ⁻¹' {y} ⊆ W) :
    ∃ ε : ℝ, 0 < ε ∧ f ⁻¹' Metric.closedBall y ε ⊆ W := by
  have hc : IsClosed (f '' Wᶜ) := hf.isClosedMap _ hW.isClosed_compl
  have hy : y ∉ f '' Wᶜ := by
    rintro ⟨x, hx, rfl⟩; exact hx (h rfl)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl y hy
  refine ⟨ε / 2, half_pos hε, fun x hx => ?_⟩
  by_contra hxW
  have hmem : f x ∈ Metric.ball y ε :=
    Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (half_lt_self hε))
  exact hball hmem ⟨x, hxW, rfl⟩

theorem exists_closedBall_preimage_subset
    {X : Type u} [TopologicalSpace X] {E : Type v} [NormedAddCommGroup E]
    (f : X → E) (hf : IsProperMap f) (W : Set X) (hW : IsOpen W)
    (hzero : f ⁻¹' {0} ⊆ W) :
    ∃ ε : ℝ, 0 < ε ∧ f ⁻¹' Metric.closedBall 0 ε ⊆ W :=
  properMetricShrinking f hf 0 W hW hzero

end Shrinking

section DiscCompact

theorem incidenceProjection_proper (row : Bool) : IsProperMap (incidenceProjection row) := by
  cases row
  · exact columnProjection_proper
  · exact rowProjection_properSurjective.1

theorem closedDisc_compact (row : Bool) (r : ℝ) (_hr : 0 < r) : IsCompact (closedDisc row r) := by
  have hK : IsCompact {A : Node | ‖A.val‖ ≤ r} := by
    have h1 : IsCompact {A : Mat | A.det = 0 ∧ ‖A‖ ≤ r} :=
      (ProperSpace.isCompact_closedBall (0 : Mat) r).of_isClosed_subset
        ((isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).inter
          (isClosed_le continuous_norm continuous_const))
        (fun A hA => by simpa using hA.2)
    have h2 : Topology.IsClosedEmbedding (Subtype.val : Node → Mat) :=
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).isClosedEmbedding_subtypeVal
    have := h2.isCompact_preimage h1
    convert this using 1
    ext A; simp [A.property]
  exact (incidenceProjection_proper row).isCompact_preimage hK

end DiscCompact

section NormFormula

theorem column_tautological (x : ColumnIncidence) :
    ((incidenceComparison.val.symm.trans twoChartTotalSpace) x).val.2 =
      (fun k => x.val.1.val k 0, fun k => x.val.1.val k 1) := by
  have hq : x.val.2.rep 0 ≠ 0 ∨ x.val.2.rep 1 ≠ 0 := by
    by_contra hc; push Not at hc
    apply x.val.2.rep_nonzero
    funext i; fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  have e0 : incidenceComparison.val.symm x = columnInv x := rfl
  rcases hq with h | h
  · set v : Fin 3 → ℂ := ![southChart x.val.2, x.val.1.val 0 0, x.val.1.val 0 1]
    have hx : columnNorth v = x := columnNorth_inv x h
    have e1 : (incidenceComparison.val.symm.trans twoChartTotalSpace) x = sumNorth v := by
      show twoChartTotalSpace (incidenceComparison.val.symm x) = _
      rw [e0, columnInv_eq₀ x h]
      exact congrFun twoChartTotalSpace_spec.2.1 v
    rw [e1]
    conv_rhs => rw [← hx]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      fin_cases k <;> simp [sumNorth, columnNorth, columnMatrix₀, mul_comm]
  · set v : Fin 3 → ℂ := ![northChart x.val.2, x.val.1.val 1 0, x.val.1.val 1 1]
    have hx : columnSouth v = x := columnSouth_inv x h
    have e1 : (incidenceComparison.val.symm.trans twoChartTotalSpace) x = sumSouth v := by
      show twoChartTotalSpace (incidenceComparison.val.symm x) = _
      rw [e0, columnInv_eq₁ x h]
      exact congrFun twoChartTotalSpace_spec.2.2 v
    rw [e1]
    conv_rhs => rw [← hx]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      fin_cases k <;> simp [sumSouth, columnSouth, columnMatrix₁, mul_comm]

theorem mat_norm_sq' (A : Mat) : ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [mat_norm_sq]; simp [Complex.sq_norm]

theorem incidenceNorm_sq (row : Bool) (x : Incidence row) :
    incidenceNorm row x ^ 2 =
      hermitianNorm (tautologicalIncidenceHomeomorph row x).val.2.1 ^ 2 +
      hermitianNorm (tautologicalIncidenceHomeomorph row x).val.2.2 ^ 2 := by
  cases row
  · have e := column_tautological x
    show ‖x.val.1.val‖ ^ 2 = hermitianNorm ((incidenceComparison.val.symm.trans twoChartTotalSpace) x).val.2.1 ^ 2 +
      hermitianNorm ((incidenceComparison.val.symm.trans twoChartTotalSpace) x).val.2.2 ^ 2
    rw [e, hermitianNorm_sq, hermitianNorm_sq, mat_norm_sq']
    simp only [Fin.sum_univ_two]; ring
  · have e := rowTotalSpaceComparison.property.2.1 x
    show ‖x.val.1.val‖ ^ 2 = hermitianNorm (rowTotalSpaceComparison.val x).val.2.1 ^ 2 +
      hermitianNorm (rowTotalSpaceComparison.val x).val.2.2 ^ 2
    rw [e, hermitianNorm_sq, hermitianNorm_sq, mat_norm_sq']
    simp only [Fin.sum_univ_two]

end NormFormula

section IncidenceSmooth

attribute [local instance] matSelfCharted

theorem incidence_realManifold (row : Bool) :
    letI := (incidenceAtlas row).charts
    IsManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ (Incidence row) := by
  let := (incidenceAtlas row).charts
  have := incidenceAtlas_manifold row
  exact isManifold_real_of_complex

theorem incidence_matrix_holomorphic (row : Bool) :
    letI := (incidenceAtlas row).charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun x : Incidence row => (incidenceProjection row x).val) := by
  cases row
  · let := columnAtlas.charts
    exact contMDiff_fst.comp columnInclusion_holomorphic
  · exact rowMatrix_holomorphic

theorem incidence_entry_smooth (row : Bool) (i j : Fin 2) :
    letI := (incidenceAtlas row).charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : Incidence row => (incidenceProjection row x).val i j) := by
  let := (incidenceAtlas row).charts
  have := incidenceAtlas_manifold row
  have h : ContMDiff 𝓘(ℂ, Mat) 𝓘(ℂ, ℂ) 1 (fun A : Mat => A i j) := (entryCLM i j).contMDiff
  have h1 := contMDiff_infty_of_one (h.comp (incidence_matrix_holomorphic row))
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h1 x)

theorem incidence_entries_smooth (row : Bool) :
    letI := (incidenceAtlas row).charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun x : Incidence row => (fun i j => (incidenceProjection row x).val i j : Fin 2 → Fin 2 → ℂ)) := by
  let := (incidenceAtlas row).charts
  exact contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => incidence_entry_smooth row i j

theorem contDiff_matNorm_sq : ContDiff ℝ ∞ (fun B : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, ‖B i j‖ ^ 2) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => (contDiff_norm_sq ℝ).comp (contDiff_apply_apply ℝ ℂ i j)

theorem incidenceNorm_eq_sqrt (row : Bool) (x : Incidence row) :
    incidenceNorm row x = Real.sqrt (∑ i, ∑ j, ‖(incidenceProjection row x).val i j‖ ^ 2) := by
  rw [← mat_norm_sq, Real.sqrt_sq (norm_nonneg _)]; rfl

theorem incidenceNorm_smoothAt (row : Bool) {x : Incidence row} (hx : incidenceNorm row x ≠ 0) :
    letI := (incidenceAtlas row).charts
    ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞ (incidenceNorm row) x := by
  let := (incidenceAtlas row).charts
  have e : incidenceNorm row = (fun B : Fin 2 → Fin 2 → ℂ => Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)) ∘
      (fun x : Incidence row => (fun i j => (incidenceProjection row x).val i j : Fin 2 → Fin 2 → ℂ)) :=
    funext (incidenceNorm_eq_sqrt row)
  rw [e]
  have h0 : (∑ i, ∑ j, ‖(incidenceProjection row x).val i j‖ ^ 2) ≠ 0 := by
    rw [← mat_norm_sq]; exact pow_ne_zero 2 hx
  have hc : ContDiffAt ℝ ∞ (fun B : Fin 2 → Fin 2 → ℂ => Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2))
      (fun i j => (incidenceProjection row x).val i j) :=
    (Real.contDiffAt_sqrt h0).comp (f := fun B : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, ‖B i j‖ ^ 2) _
      contDiff_matNorm_sq.contDiffAt
  exact hc.comp_contMDiffAt (incidence_entries_smooth row x)

theorem incidence_eq_of_projection (row : Bool) {x y : Incidence row}
    (h : (incidenceProjection row x).val = (incidenceProjection row y).val) (h0 : (incidenceProjection row x).val ≠ 0) :
    x = y := by
  cases row
  · have hx : x ∈ columnPuncture := h0
    have hy : y ∈ columnPuncture := (h ▸ h0 : (incidenceProjection false y).val ≠ 0)
    have ex := puncturedColumnInverse.val.apply_symm_apply ⟨x, hx⟩
    have ey := puncturedColumnInverse.val.apply_symm_apply ⟨y, hy⟩
    rw [puncturedColumnInverse.property.2] at ex ey
    have : (⟨columnProjection x, hx⟩ : nodePuncture) = ⟨columnProjection y, hy⟩ :=
      Subtype.ext (Subtype.ext h)
    rw [this] at ex
    exact congrArg Subtype.val (ex.symm.trans ey)
  · have hx : x ∈ rowPuncture := h0
    have hy : y ∈ rowPuncture := (h ▸ h0 : (incidenceProjection true y).val ≠ 0)
    have ex := puncturedRowInverse.val.apply_symm_apply ⟨x, hx⟩
    have ey := puncturedRowInverse.val.apply_symm_apply ⟨y, hy⟩
    rw [puncturedRowInverse.property.2] at ex ey
    have : (⟨rowProjection x, hx⟩ : nodePuncture) = ⟨rowProjection y, hy⟩ :=
      Subtype.ext (Subtype.ext h)
    rw [this] at ex
    exact congrArg Subtype.val (ex.symm.trans ey)

theorem columnChart_smooth (i : Fin 2) :
    letI := columnAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (columnChart i) := by
  let := columnAtlas.charts
  have := columnAtlas.manifold
  have h := contMDiff_infty_of_one (columnChart_hol i)
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h x)

theorem rowColumnHomeo_symm_smooth :
    letI := columnAtlas.charts
    letI := rowAtlas.charts
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ rowColumnHomeo.symm := by
  let := columnAtlas.charts
  let := rowAtlas.charts
  have := columnAtlas.manifold
  have := rowAtlas.manifold
  have h := contMDiff_infty_of_one rowColumnHomeo_bihol.2
  exact fun x => contMDiffAt_real_of_complex (n := ⊤) (h x)

theorem exists_vec_ne_zero {s : Fin 2 → ℂ} (h : s ≠ 0) : ∃ i, s i ≠ 0 := by
  by_contra hc; push Not at hc; exact h (funext hc)

theorem outer_ne_zero {s l : Fin 2 → ℂ} (hs : s ≠ 0) (hl : l ≠ 0) : outer s l ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_vec_ne_zero hs
  obtain ⟨j, hj⟩ := exists_vec_ne_zero hl
  intro h
  exact mul_ne_zero hi hj (congrFun (congrFun h i) j)

theorem outer_transpose (s l : Fin 2 → ℂ) : (outer s l).transpose = outer l s := by
  funext a b; simp [outer, Matrix.transpose_apply, mul_comm]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

/-- Maps into a resolution given by the outer product of two smooth nonvanishing vectors. -/
theorem incidence_contMDiffAt_of_outer (row : Bool) {F : X → Incidence row} {s l : X → Fin 2 → ℂ} {x : X}
    (hs : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 2 → ℂ) ∞ s x) (hl : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 2 → ℂ) ∞ l x)
    (hs0 : s x ≠ 0) (hl0 : l x ≠ 0)
    (heq : ∀ᶠ y in 𝓝 x, (incidenceProjection row (F y)).val = outer (s y) (l y)) :
    letI := (incidenceAtlas row).charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞ F x := by
  let := (incidenceAtlas row).charts
  have hsl : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∞ (fun y => (s y, l y)) x :=
    hs.prodMk_space hl
  have hlc : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∞ (fun y => (l y, s y)) x :=
    hl.prodMk_space hs
  cases row
  · let := columnAtlas.charts
    obtain ⟨i, hi⟩ := exists_vec_ne_zero hs0
    have hO : ∀ᶠ y in 𝓝 x, s y i ≠ 0 :=
      ((continuous_apply i).continuousAt.comp hs.continuousAt).eventually_ne hi
    have hG : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞
        (fun y => columnChart i (columnCoords i (s y, l y))) x :=
      (columnChart_smooth i _).comp x ((contDiffAt_columnCoords i (p := (s x, l x)) hi).comp_contMDiffAt
        (f := fun y => (s y, l y)) (x := x) hsl)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [heq, hO, (continuous_apply i).continuousAt.comp hs.continuousAt |>.eventually_ne hi,
      hl.continuousAt.eventually_ne hl0] with y hy hyi _ hyl
    refine incidence_eq_of_projection false ?_ ?_
    · rw [hy]; exact (columnChart_outer i (s y, l y) hyi).symm
    · rw [hy]; exact outer_ne_zero (fun h => hyi (by rw [h]; rfl)) hyl
  · let := columnAtlas.charts
    let := rowAtlas.charts
    obtain ⟨k, hk⟩ := exists_vec_ne_zero hl0
    have hO : ∀ᶠ y in 𝓝 x, l y k ≠ 0 :=
      ((continuous_apply k).continuousAt.comp hl.continuousAt).eventually_ne hk
    have hG : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞
        (fun y => rowColumnHomeo.symm (columnChart k (columnCoords k (l y, s y)))) x :=
      (rowColumnHomeo_symm_smooth _).comp x ((columnChart_smooth k _).comp x
        ((contDiffAt_columnCoords k (p := (l x, s x)) hk).comp_contMDiffAt
          (f := fun y => (l y, s y)) (x := x) hlc))
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [heq, hO, hs.continuousAt.eventually_ne hs0] with y hy hyk hys
    refine incidence_eq_of_projection true ?_ ?_
    · rw [hy]
      show outer (s y) (l y) = ((columnChart k (columnCoords k (l y, s y))).val.1.val).transpose
      rw [columnChart_outer k (l y, s y) hyk, outer_transpose]
    · rw [hy]; exact outer_ne_zero hys (fun h => hyk (by rw [h]; rfl))

end IncidenceSmooth

section IntoSpheres

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

theorem sphere_contMDiffAt_of_coe {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {F : X → Metric.sphere (0 : E) 1} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ (fun y => (F y : E)) x) :
    ContMDiffAt 𝓘(ℝ, G) (𝓡 n) ∞ F x := by
  let U : TopologicalSpace.Opens E := ⟨{v | v ≠ 0}, isOpen_ne⟩
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : U => ‖v.val‖⁻¹ • v.val) := fun v =>
    contMDiffAt_subtype_iff.2 (ContDiffAt.contMDiffAt
      (((contDiffAt_norm ℝ v.property).inv (norm_ne_zero_iff.2 v.property)).smul contDiffAt_id))
  have hf' : ∀ v : U, ‖v.val‖⁻¹ • v.val ∈ Metric.sphere (0 : E) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 v.property)]
  have hN := hf.codRestrict_sphere (n := n) hf'
  let g : X → U := fun y => ⟨(F y : E), ne_zero_of_mem_unit_sphere (F y)⟩
  have hg : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ g x := real_contMDiffAt_into_open.2 h
  have e : F = Set.codRestrict _ _ hf' ∘ g := by
    funext y
    apply Subtype.ext
    show (F y : E) = ‖(F y : E)‖⁻¹ • (F y : E)
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  rw [e]
  exact (hN _).comp x hg

attribute [local instance] factFinrankThree factFinrankFour in
theorem imaginaryUnit_contMDiffAt_of_val {F : X → ImaginaryUnit} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ) ∞ (fun y => (F y).val) x) :
    letI := imaginaryUnitAtlas.charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 2) ∞ F x := by
  let := imaginaryUnitAtlas.charts
  have h1 : ContMDiffAt 𝓘(ℝ, G) (𝓡 2) ∞ (fun y => sphereTwoCoordinateHomeomorph (F y)) x :=
    sphere_contMDiffAt_of_coe (E := RModel 3) (contDiff_imaginaryCoords.contMDiff.contMDiffAt.comp x h)
  have e : F = sphereTwoCoordinateHomeomorph.symm ∘ fun y => sphereTwoCoordinateHomeomorph (F y) := by
    funext y; simp
  rw [e]
  exact (quaternionSphereAtlases_spec.2.2.2.1 _).comp x h1

attribute [local instance] factFinrankThree factFinrankFour in
theorem quaternionUnit_contMDiffAt_of_val {F : X → QuaternionUnit} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ) ∞ (fun y => (F y).val) x) :
    letI := quaternionUnitAtlas.charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 3) ∞ F x := by
  let := quaternionUnitAtlas.charts
  have h1 : ContMDiffAt 𝓘(ℝ, G) (𝓡 3) ∞ (fun y => sphereThreeCoordinateHomeomorph (F y)) x :=
    sphere_contMDiffAt_of_coe (E := RModel 4)
      ((Quaternion.linearIsometryEquivTuple.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x h)
  have e : F = sphereThreeCoordinateHomeomorph.symm ∘ fun y => sphereThreeCoordinateHomeomorph (F y) := by
    funext y; simp
  rw [e]
  exact (quaternionSphereAtlases_spec.2.2.2.2.2 _).comp x h1

theorem sphereProduct_contMDiffAt_of_inclusion {F : X → ImaginaryUnit × QuaternionUnit} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ × Quaternion ℝ) ∞ (fun y => sphereProductInclusion (F y)) x) :
    letI := sphereProductAtlas.charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 2 × RModel 3) ∞ F x := by
  let := sphereProductAtlas.charts
  have h1 : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ) ∞ (fun y => (F y).1.val) x :=
    (contDiff_fst (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x h
  have h2 : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ) ∞ (fun y => (F y).2.val) x :=
    (contDiff_snd (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x h
  have hp := (letI := imaginaryUnitAtlas.charts; letI := quaternionUnitAtlas.charts
    (imaginaryUnit_contMDiffAt_of_val h1).prodMk (quaternionUnit_contMDiffAt_of_val h2))
  rw [modelWithCornersSelf_prod (E := RModel 2) (F := RModel 3)]
  exact hp

end IntoSpheres

section LinkMaps

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type} [TopologicalSpace X] [ChartedSpace G X]

theorem link_matrix_eq (A : Link) :
    (linkPoint (quaternionLinkHomeo (linkHomeo.symm A))).val.val = A.val.val := by
  exact (congrArg (fun q : nodePuncture => q.val.val) (congrFun linkInclusion_eq A)).symm

/-- A map into the link is smooth when its matrix entries are. -/
theorem link_contMDiffAt_of_matrix {F : X → Link} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
      (fun y => (fun i j => (F y).val.val i j : Fin 2 → Fin 2 → ℂ)) x) :
    letI := linkAtlas.charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 5) ∞ F x := by
  let := linkAtlas.charts
  let := sphereProductAtlas.charts
  obtain ⟨i, j, hij⟩ := exists_matEntry_ne_zero (link_ne_zero (F x))
  have hO : ∀ᶠ y in 𝓝 x, (F y).val.val i j ≠ 0 :=
    ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp
      h.continuousAt)).eventually_ne hij
  set D' : Link → ImaginaryUnit × QuaternionUnit := fun A => quaternionLinkHomeo (linkHomeo.symm A)
  have hR : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Quaternion ℝ × Quaternion ℝ) ∞
      (fun y => linkRetraction i j (fun i j => (F y).val.val i j)) x :=
    (contDiffAt_linkRetraction i j hij).comp_contMDiffAt
      (f := fun y => (fun i j => (F y).val.val i j : Fin 2 → Fin 2 → ℂ)) h
  have hP : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 2 × RModel 3) ∞ (fun y => D' (F y)) x := by
    refine sphereProduct_contMDiffAt_of_inclusion (hR.congr_of_eventuallyEq ?_)
    filter_upwards [hO] with y hy
    have hy' : (linkPoint (D' (F y))).val.val i j ≠ 0 := by rw [link_matrix_eq]; exact hy
    have := linkRetraction_linkPoint i j (D' (F y)) hy'
    rw [link_matrix_eq] at this
    exact this.symm
  have e : F = (fun z => linkHomeo (quaternionLinkHomeo.symm z)) ∘ fun y => D' (F y) := by
    funext y; simp [D']
  rw [e]
  exact (linkSphere_smooth.2 _).comp x hP

/-- Scaled link points give smooth maps into a resolution. -/
theorem incidence_contMDiffAt_of_link (row : Bool) {F : X → Link} {c : X → ℝ} {Gm : X → Incidence row} {x : X}
    (hF : letI := linkAtlas.charts; ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 5) ∞ F x)
    (hc : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, ℝ) ∞ c x) (hc0 : c x ≠ 0)
    (heq : ∀ᶠ y in 𝓝 x, (incidenceProjection row (Gm y)).val = (c y : ℂ) • (F y).val.val) :
    letI := (incidenceAtlas row).charts
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 3 → ℂ) ∞ Gm x := by
  let := linkAtlas.charts
  let := sphereProductAtlas.charts
  set z : X → ImaginaryUnit × QuaternionUnit := fun y => quaternionLinkHomeo (linkHomeo.symm (F y))
  have hz : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, RModel 2 × RModel 3) ∞ z x := (linkSphere_smooth.1 _).comp x hF
  obtain ⟨i, hy⟩ := exists_off_pole (z x).1
  have hO : ∀ᶠ y in 𝓝 x, (z y).1.val ≠ slicePole i :=
    hz.continuousAt.preimage_mem_nhds ((isOpen_offPole i).mem_nhds hy)
  have hpa : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∞
      (fun y => pairAmbient i (sphereProductInclusion (z y))) x :=
    (contDiffAt_pairAmbient i hy (z x).1.property.1 (z x).1.property.2).comp_contMDiffAt
      ((sphereProductInclusion_smooth _).comp x hz)
  have hs : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun y => (pairAmbient i (sphereProductInclusion (z y))).1) x :=
    (contDiff_fst (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x hpa
  have hl : ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun y => (c y : ℂ) • (pairAmbient i (sphereProductInclusion (z y))).2) x :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ))).smul
      (contDiff_snd (𝕜 := ℝ))).contMDiff.contMDiffAt.comp
      (g := fun p : ℝ × (Fin 2 → ℂ) => (p.1 : ℂ) • p.2) x
      (hc.prodMk_space ((contDiff_snd (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x hpa))
  have hs0 := pairAmbient_ne_zero i (z x) hy
  have hl0 : (pairAmbient i (sphereProductInclusion (z x))).2 ≠ 0 := by
    intro h0
    have h1 := (sliceSection i (z x) hy).val.2.property
    have : (sliceSection i (z x) hy).val.2.val = 0 := h0
    rw [this] at h1
    simp [hermitianNorm] at h1
  refine incidence_contMDiffAt_of_outer row hs hl (fun h => hs0 (by rw [h]; rfl))
    (smul_ne_zero (by exact_mod_cast hc0) hl0) ?_
  filter_upwards [heq, hO] with y hy1 hy2
  rw [hy1, outer_smul_right, ← linkPoint_val i (z y) hy2, link_matrix_eq]

end LinkMaps

section BoundaryLink

theorem incidenceInverse_projection (row : Bool) (A : Node) (h : A.val ≠ 0) :
    incidenceProjection row (incidenceInverse row A h) = A := by
  cases row
  · exact puncturedColumnInverse.property.1 ⟨A, h⟩
  · exact puncturedRowInverse.property.1 ⟨A, h⟩

theorem continuous_incidenceInverse_comp (row : Bool) {X : Type} [TopologicalSpace X] {f : X → Node}
    (hf : Continuous f) (h : ∀ x, (f x).val ≠ 0) :
    Continuous fun x => incidenceInverse row (f x) (h x) := by
  cases row
  · exact continuous_subtype_val.comp (puncturedColumnInverse.val.continuous.comp (Continuous.subtype_mk hf h))
  · exact continuous_subtype_val.comp (puncturedRowInverse.val.continuous.comp (Continuous.subtype_mk hf h))

theorem node_smul_det (c : ℂ) (A : Node) : (c • A.val).det = 0 := by
  rw [Matrix.det_smul, A.property, mul_zero]

theorem norm_real_smul_mat (c : ℝ) (A : Mat) : ‖(c : ℂ) • A‖ = |c| * ‖A‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- The boundary sphere bundle is the link, scaled by `r`. -/
def boundaryHomeo (row : Bool) (r : ℝ) (hr : 0 < r) : discBoundary row r ≃ₜ Link where
  toFun x := ⟨⟨(r⁻¹ : ℂ) • (incidenceProjection row x.val).val, node_smul_det _ _⟩, by
    show ‖(r⁻¹ : ℂ) • (incidenceProjection row x.val).val‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have : incidenceNorm row x.val = r := x.property
    rw [show ‖(incidenceProjection row x.val).val‖ = r from this, inv_mul_cancel₀ hr.ne']⟩
  invFun A := ⟨incidenceInverse row ⟨(r : ℂ) • A.val.val, node_smul_det _ _⟩
      (smul_ne_zero (by exact_mod_cast hr.ne') (link_ne_zero A)), by
    show ‖(incidenceProjection row (incidenceInverse row _ _)).val‖ = r
    rw [incidenceInverse_projection]
    show ‖(r : ℂ) • A.val.val‖ = r
    rw [norm_real_smul_mat, A.property, abs_of_pos hr, mul_one]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : incidenceNorm row x.val = r := x.property
    refine incidence_eq_of_projection row ?_ ?_
    · rw [incidenceInverse_projection]
      show (r : ℂ) • ((r⁻¹ : ℂ) • (incidenceProjection row x.val).val) = _
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
    · rw [incidenceInverse_projection]
      show (r : ℂ) • ((r⁻¹ : ℂ) • (incidenceProjection row x.val).val) ≠ 0
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
      intro h0; rw [incidenceNorm, h0, norm_zero] at hx; exact hr.ne hx
  right_inv A := by
    apply Subtype.ext; apply Subtype.ext
    show (r⁻¹ : ℂ) • (incidenceProjection row (incidenceInverse row _ _)).val = A.val.val
    rw [incidenceInverse_projection]
    show (r⁻¹ : ℂ) • ((r : ℂ) • A.val.val) = A.val.val
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.comp
      ((continuous_incidenceProjection row).comp continuous_subtype_val)).const_smul ((r : ℂ)⁻¹)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hf : Continuous (fun A : Link => (⟨(r : ℂ) • A.val.val, node_smul_det _ _⟩ : Node)) :=
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).const_smul (r : ℂ)) _
    exact continuous_incidenceInverse_comp row hf _

/-- The smooth structure of the boundary sphere bundle, from the link. -/
def discBoundaryAtlas (row : Bool) (r : ℝ) (hr : 0 < r) : RealAtlas (RModel 5) (discBoundary row r) :=
  letI := linkAtlas.charts
  ⟨ManifoldAtlasTransport.chartedSpace (boundaryHomeo row r hr).symm, by
    have := linkAtlas.smooth
    exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, RModel 5) ∞ (boundaryHomeo row r hr).symm⟩

theorem boundaryHomeo_smooth (row : Bool) (r : ℝ) (hr : 0 < r) :
    letI := (discBoundaryAtlas row r hr).charts
    letI := linkAtlas.charts
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ (boundaryHomeo row r hr) ∧
    ContMDiff 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) ∞ (boundaryHomeo row r hr).symm := by
  let := linkAtlas.charts
  have h := transport_real_smooth (E := RModel 5) (boundaryHomeo row r hr).symm
  exact ⟨h.2, h.1⟩

/-- The boundary sphere bundle is diffeomorphic to the link. -/
def boundaryLink (row : Bool) (r : ℝ) (hr : 0 < r) :
    letI := (discBoundaryAtlas row r hr).charts
    letI := linkAtlas.charts
    {e : Diffeomorph 𝓘(ℝ,RModel 5) 𝓘(ℝ,RModel 5) (discBoundary row r) Link ∞ //
      (∀ x, (e x).val.val = (r⁻¹ : ℂ) • (incidenceProjection row x.val).val) ∧
      ∀ A, ∃ h : ((r : ℂ) • A.val.val) ≠ 0,
        (e.symm A).val = incidenceInverse row ⟨(r : ℂ) • A.val.val,node_smul_det _ _⟩ h} :=
  letI := (discBoundaryAtlas row r hr).charts
  letI := linkAtlas.charts
  ⟨{ toEquiv := (boundaryHomeo row r hr).toEquiv
     contMDiff_toFun := (boundaryHomeo_smooth row r hr).1
     contMDiff_invFun := (boundaryHomeo_smooth row r hr).2 }, fun _ => rfl,
    fun A => ⟨smul_ne_zero (by exact_mod_cast hr.ne') (link_ne_zero A), rfl⟩⟩

end BoundaryLink

section RadialCollar

theorem incidenceProjection_scale (row : Bool) (c : ℝ) (x : Incidence row) :
    (incidenceProjection row (scaleIncidence row c x)).val = (c : ℂ) • (incidenceProjection row x).val := by
  cases row <;> rfl

theorem incidenceNorm_scale (row : Bool) (c : ℝ) (x : Incidence row) :
    incidenceNorm row (scaleIncidence row c x) = |c| * incidenceNorm row x := by
  rw [incidenceNorm, incidenceProjection_scale, norm_real_smul_mat]; rfl

theorem scaleIncidence_scale (row : Bool) (a b : ℝ) (x : Incidence row) :
    scaleIncidence row a (scaleIncidence row b x) = scaleIncidence row (a * b) x := by
  cases row <;> (apply Subtype.ext; apply Prod.ext; apply Subtype.ext
                 · show (a : ℂ) • ((b : ℂ) • _) = ((a * b : ℝ) : ℂ) • _
                   rw [smul_smul, Complex.ofReal_mul]
                 · rfl)

theorem scaleIncidence_one (row : Bool) (x : Incidence row) : scaleIncidence row 1 x = x := by
  cases row <;> (apply Subtype.ext; apply Prod.ext; apply Subtype.ext; simp [scaleIncidence]) <;> rfl

/-- The open annulus `a < ‖A‖ < b`. -/
def radialAnnulus (row : Bool) (a b : ℝ) : TopologicalSpace.Opens (Incidence row) :=
  ⟨{x | a < incidenceNorm row x ∧ incidenceNorm row x < b},
    (isOpen_lt continuous_const (continuous_incidenceNorm row)).inter
      (isOpen_lt (continuous_incidenceNorm row) continuous_const)⟩

end RadialCollar

section RadialCollar'

theorem continuous_scaleIncidence_comp (row : Bool) {X : Type} [TopologicalSpace X] {f : X → ℝ}
    {g : X → Incidence row} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => scaleIncidence row (f x) (g x) := by
  cases row
  · exact Continuous.subtype_mk ((Continuous.subtype_mk ((Complex.continuous_ofReal.comp hf).smul
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp hg)))) _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hg))) _
  · exact Continuous.subtype_mk ((Continuous.subtype_mk ((Complex.continuous_ofReal.comp hf).smul
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp hg)))) _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hg))) _

theorem collar_norm (row : Bool) {r δ : ℝ} (hr : 0 < r) (hδr : δ < r) (q : discBoundary row r)
    (t : Set.Ioo (-δ) δ) : incidenceNorm row (scaleIncidence row (1 + t.val / r) q.val) = r + t.val := by
  rw [incidenceNorm_scale, show incidenceNorm row q.val = r from q.property]
  have h1 : 0 < 1 + t.val / r := by
    have := t.property.1
    have : -1 < t.val / r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  rw [abs_of_pos h1]; field_simp

/-- The radial collar as a homeomorphism. -/
def collarHomeo (row : Bool) (r δ : ℝ) (hr : 0 < r) (_hδ : 0 < δ) (hδr : δ < r) :
    discBoundary row r × Set.Ioo (-δ) δ ≃ₜ radialAnnulus row (r-δ) (r+δ) where
  toFun p := ⟨scaleIncidence row (1 + p.2.val/r) p.1.val, by
    show r - δ < _ ∧ _ < r + δ
    rw [collar_norm row hr hδr]
    exact ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩⟩
  invFun y := (⟨scaleIncidence row (r / incidenceNorm row y.val) y.val, by
      have hy : r - δ < incidenceNorm row y.val := y.property.1
      show incidenceNorm row _ = r
      rw [incidenceNorm_scale, abs_of_pos (div_pos hr (by linarith)), div_mul_cancel₀ _ (by linarith)]⟩,
    ⟨incidenceNorm row y.val - r, by
      have hy := y.property
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
  left_inv p := by
    have hn := collar_norm row hr hδr p.1 p.2
    have hpos : 0 < r + p.2.val := by linarith [p.2.property.1]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show scaleIncidence row (r / incidenceNorm row (scaleIncidence row (1 + p.2.val/r) p.1.val))
        (scaleIncidence row (1 + p.2.val/r) p.1.val) = p.1.val
      rw [hn, scaleIncidence_scale, show r / (r + p.2.val) * (1 + p.2.val / r) = 1 by field_simp,
        scaleIncidence_one]
    · show incidenceNorm row (scaleIncidence row (1 + p.2.val/r) p.1.val) - r = p.2.val
      rw [hn]; ring
  right_inv y := by
    apply Subtype.ext
    have hy : r - δ < incidenceNorm row y.val := y.property.1
    have hpos : 0 < incidenceNorm row y.val := by linarith
    show scaleIncidence row (1 + (incidenceNorm row y.val - r) / r)
      (scaleIncidence row (r / incidenceNorm row y.val) y.val) = y.val
    rw [scaleIncidence_scale, show (1 + (incidenceNorm row y.val - r) / r) * (r / incidenceNorm row y.val) = 1 by
      field_simp; ring, scaleIncidence_one]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_scaleIncidence_comp row ?_
      (continuous_subtype_val.comp continuous_fst)) _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const r)
  continuous_invFun := by
    have hn : Continuous fun y : radialAnnulus row (r-δ) (r+δ) => incidenceNorm row y.val :=
      (continuous_incidenceNorm row).comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_scaleIncidence_comp row
      (continuous_const.div hn fun y => by linarith [y.property.1]) continuous_subtype_val) _)
      (Continuous.subtype_mk (hn.sub continuous_const) _)

end RadialCollar'

section RadialCollarSmooth

theorem collarHomeo_smooth (row : Bool) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r) :
    letI := (incidenceAtlas row).charts
    letI := (discBoundaryAtlas row r hr).charts
    letI : ChartedSpace ℝ (Set.Ioo (-δ) δ) := inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    letI : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
      prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
    ContMDiff 𝓘(ℝ,RModel 5 × ℝ) 𝓘(ℝ,Fin 3 → ℂ) ∞ (collarHomeo row r δ hr hδ hδr) ∧
    ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,RModel 5 × ℝ) ∞ (collarHomeo row r δ hr hδ hδr).symm := by
  let := (incidenceAtlas row).charts
  let := (discBoundaryAtlas row r hr).charts
  let := linkAtlas.charts
  let iI : ChartedSpace ℝ (Set.Ioo (-δ) δ) :=
    inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  let iP : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
    prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
  have hI : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Set.Ioo (-δ) δ → ℝ) :=
    contMDiff_subtype_val (U := (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  have hfst : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, RModel 5) ∞
      (Prod.fst : discBoundary row r × Set.Ioo (-δ) δ → discBoundary row r) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : discBoundary row r × Set.Ioo (-δ) δ => p.2.val) := by
    rw [modelWithCornersSelf_prod]; exact hI.comp contMDiff_snd
  have hbH := boundaryHomeo_smooth row r hr
  refine ⟨fun p => ?_, fun y => ?_⟩
  · rw [real_contMDiffAt_into_open]
    refine incidence_contMDiffAt_of_link row (F := fun p => boundaryHomeo row r hr p.1)
      (c := fun p => r + p.2.val) ((hbH.1.comp hfst) p)
      ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp (g := fun t : ℝ => r + t) p (hsnd p))
      (by linarith [p.2.property.1]) (Filter.Eventually.of_forall fun q => ?_)
    show (incidenceProjection row (scaleIncidence row (1 + q.2.val/r) q.1.val)).val = _
    rw [incidenceProjection_scale]
    show _ = ((r + q.2.val : ℝ) : ℂ) • ((r⁻¹ : ℂ) • (incidenceProjection row q.1.val).val)
    rw [smul_smul]
    congr 1
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast; field_simp
  · have hy : r - δ < incidenceNorm row y.val := y.property.1
    have hpos : 0 < incidenceNorm row y.val := by linarith
    have hval : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞
        (Subtype.val : radialAnnulus row (r-δ) (r+δ) → Incidence row) := contMDiff_subtype_val
    have hN : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
        (fun y : radialAnnulus row (r-δ) (r+δ) => incidenceNorm row y.val) y :=
      (incidenceNorm_smoothAt row hpos.ne').comp y (hval y)
    have hE : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞
        (fun y : radialAnnulus row (r-δ) (r+δ) =>
          (fun i j => (incidenceProjection row y.val).val i j : Fin 2 → Fin 2 → ℂ)) y :=
      (incidence_entries_smooth row _).comp y (hval y)
    have h1 : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, RModel 5) ∞
        (fun y => ((collarHomeo row r δ hr hδ hδr).symm y).1) y := by
      have hL : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, RModel 5) ∞
          (fun y => boundaryHomeo row r hr (((collarHomeo row r δ hr hδ hδr).symm y).1)) y := by
        refine link_contMDiffAt_of_matrix ?_
        have hc : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℂ) ∞
            (fun y : radialAnnulus row (r-δ) (r+δ) => ((incidenceNorm row y.val)⁻¹ : ℝ) : _ → ℂ) y :=
          Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp y (hN.inv₀ hpos.ne')
        refine ((contDiff_fst.smul contDiff_snd).contMDiff.contMDiffAt.comp
          (g := fun q : ℂ × (Fin 2 → Fin 2 → ℂ) => q.1 • q.2) y (hc.prodMk_space hE)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y' => ?_)
        have hp' : 0 < incidenceNorm row y'.val := by linarith [y'.property.1]
        funext i j
        show ((r⁻¹ : ℂ) • (incidenceProjection row
            (scaleIncidence row (r / incidenceNorm row y'.val) y'.val)).val) i j =
          (((incidenceNorm row y'.val)⁻¹ : ℝ) : ℂ) * (incidenceProjection row y'.val).val i j
        rw [incidenceProjection_scale]
        simp only [Matrix.smul_apply, smul_eq_mul]
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have hn' : (incidenceNorm row y'.val : ℂ) ≠ 0 := by exact_mod_cast hp'.ne'
        push_cast; field_simp
      have e : (fun y => ((collarHomeo row r δ hr hδ hδr).symm y).1) =
          (boundaryHomeo row r hr).symm ∘ fun y => boundaryHomeo row r hr (((collarHomeo row r δ hr hδ hδr).symm y).1) := by
        funext y; simp
      rw [e]; exact (hbH.2 _).comp y hL
    have h2 : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
        (fun y => ((collarHomeo row r δ hr hδ hδr).symm y).2) y := by
      have h3 : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, ℝ) ∞
          (fun y : radialAnnulus row (r-δ) (r+δ) => incidenceNorm row y.val - r) y :=
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp (g := fun t : ℝ => t - r) y hN
      exact (real_contMDiffAt_into_open (U := (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))).2 h3
    rw [modelWithCornersSelf_prod (E := RModel 5) (F := ℝ)]
    exact h1.prodMk h2

end RadialCollarSmooth

section RadialCollarDef

/-- The radial collar of the boundary sphere bundle. -/
def radialCollar (row : Bool) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r) :
    letI := (incidenceAtlas row).charts
    letI := (discBoundaryAtlas row r hr).charts
    letI : ChartedSpace ℝ (Set.Ioo (-δ) δ) := inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    letI : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
      prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
    {e : Diffeomorph 𝓘(ℝ,RModel 5 × ℝ) 𝓘(ℝ,Fin 3 → ℂ)
      (discBoundary row r × Set.Ioo (-δ) δ) (radialAnnulus row (r-δ) (r+δ)) ∞ //
      (∀ p, (e p).val = scaleIncidence row (1+p.2.val/r) p.1.val) ∧
      (∀ y, ((e.symm y).1.val,(e.symm y).2.val) =
        (scaleIncidence row (r/incidenceNorm row y.val) y.val,incidenceNorm row y.val-r)) ∧
      (∀ p, (e p).val ∈ closedDisc row r ↔ p.2.val ≤ 0) ∧
      (∀ p, (e p).val ∈ openDisc row r ↔ p.2.val < 0) ∧
      (∀ p, (e p).val ∈ discBoundary row r ↔ p.2.val = 0)} :=
  letI := (incidenceAtlas row).charts
  letI := (discBoundaryAtlas row r hr).charts
  letI : ChartedSpace ℝ (Set.Ioo (-δ) δ) := inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-δ) δ,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  letI : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-δ) δ) :=
    prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-δ) δ)
  ⟨{ toEquiv := (collarHomeo row r δ hr hδ hδr).toEquiv
     contMDiff_toFun := (collarHomeo_smooth row r δ hr hδ hδr).1
     contMDiff_invFun := (collarHomeo_smooth row r δ hr hδ hδr).2 }, fun _ => rfl, fun _ => rfl,
    fun p => by
      show incidenceNorm row (scaleIncidence row (1 + p.2.val/r) p.1.val) ≤ r ↔ _
      rw [collar_norm row hr hδr]; constructor <;> intro h <;> linarith,
    fun p => by
      show incidenceNorm row (scaleIncidence row (1 + p.2.val/r) p.1.val) < r ↔ _
      rw [collar_norm row hr hδr]; constructor <;> intro h <;> linarith,
    fun p => by
      show incidenceNorm row (scaleIncidence row (1 + p.2.val/r) p.1.val) = r ↔ _
      rw [collar_norm row hr hδr]; constructor <;> intro h <;> linarith⟩

end RadialCollarDef

section AnnularIso

attribute [local instance] matSelfCharted

/-- The open annulus `a < ‖A‖ < b` of the node. -/
def nodeAnnulus (a b : ℝ) : TopologicalSpace.Opens Node := ⟨{A | a < ‖A.val‖ ∧ ‖A.val‖ < b},
  (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)⟩

theorem incidenceNorm_inverse (row : Bool) (A : Node) (h : A.val ≠ 0) :
    incidenceNorm row (incidenceInverse row A h) = ‖A.val‖ := by
  rw [incidenceNorm, incidenceInverse_projection]

theorem nodeAnnulus_ne_zero {a b : ℝ} (ha : 0 < a) (A : nodeAnnulus a b) : A.val.val ≠ 0 := by
  intro h0
  have := A.property.1
  rw [show ‖A.val.val‖ = 0 by rw [h0, norm_zero]] at this
  linarith

/-- The annular homeomorphism between the node and a resolution. -/
def annularHomeo (row : Bool) (a b : ℝ) (ha : 0 < a) : nodeAnnulus a b ≃ₜ radialAnnulus row a b where
  toFun A := ⟨incidenceInverse row A.val (nodeAnnulus_ne_zero ha A), by
    show a < incidenceNorm row _ ∧ incidenceNorm row _ < b
    rw [incidenceNorm_inverse]; exact A.property⟩
  invFun x := ⟨incidenceProjection row x.val, x.property⟩
  left_inv A := Subtype.ext (incidenceInverse_projection row _ _)
  right_inv x := by
    apply Subtype.ext
    refine incidence_eq_of_projection row ?_ ?_
    · rw [incidenceInverse_projection]
    · rw [incidenceInverse_projection]
      intro h0
      have := x.property.1
      have h1 : incidenceNorm row x.val = 0 := by rw [incidenceNorm, h0, norm_zero]
      linarith
  continuous_toFun := Continuous.subtype_mk
    (continuous_incidenceInverse_comp row continuous_subtype_val _) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_incidenceProjection row).comp continuous_subtype_val) _

end AnnularIso

section AnnularIso'

attribute [local instance] matSelfCharted

/-- The annular isomorphism of the column resolution, from the node side. -/
def annularColumnIso (a b : ℝ) (ha : 0 < a) : {e : ReducedAnalytic.EvaluatedIso
    (nodeEvaluated.restrict (nodeAnnulus a b))
    ((ReducedAnalytic.manifoldEvaluated (incidenceAtlas false)).restrict (radialAnnulus false a b)) //
      ∀ A, e.iso.hom.base A = annularHomeo false a b ha A} := by
  classical
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    (nodeAnnulus a b)
  let mB := restrictModel (manifoldModel columnAtlas) (radialAnnulus false a b)
  let h := annularHomeo false a b ha
  let FUc : Opens ((manifoldEvaluated columnAtlas).restrict (radialAnnulus false a b)).Space ⥤
      Opens (manifoldEvaluated columnAtlas).Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((radialAnnulus false a b).isOpen.isOpenEmbedding_subtypeVal
        (X := (manifoldEvaluated columnAtlas).Space)).isOpenMap
  let FUn : Opens (nodeEvaluated.restrict (nodeAnnulus a b)).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((nodeAnnulus a b).isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl⟩
  · intro V s
    let := columnAtlas.charts
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeAnnulus a b)).Space)
      (Y := ((manifoldEvaluated columnAtlas).restrict (radialAnnulus false a b)).Space) h).hom).obj V
    let Uc : Opens ColumnIncidence := FUc.obj V
    let f : Uc → ℂ := (manifoldModel columnAtlas).val Uc s
    have hf : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ f := s.2
      exact h'.of_le (by exact_mod_cast le_top)
    have hz0 : ∀ z : FUn.obj P, z.val.val ≠ 0 := fun z => by
      obtain ⟨a', _, ha'⟩ := z.property
      rw [← ha']; exact nodeAnnulus_ne_zero ha a'
    have hzU : ∀ z : FUn.obj P, columnLiftOf z.val (hz0 z) ∈ Uc := fun z => by
      obtain ⟨a', haP, ha'⟩ := z.property
      have hz : z.val ∈ nodeAnnulus a b := ha' ▸ a'.property
      have : a' = ⟨z.val, hz⟩ := Subtype.ext ha'
      subst this
      exact ⟨h ⟨z.val, hz⟩, haP, rfl⟩
    let tf : FUn.obj P → ℂ := fun z => f ⟨columnLiftOf z.val (hz0 z), hzU z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FUn.obj P) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := node_localExtension Uc f hf z.val (hz0 z) (hzU z)
      exact ⟨W, hW, hzW, g, hg, fun z' hz' => he z'.val (hz0 z') (hzU z') hz'⟩
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    let := columnAtlas.charts
    have := columnAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeAnnulus a b)).Space)
      (Y := ((manifoldEvaluated columnAtlas).restrict (radialAnnulus false a b)).Space) h).hom).obj V
    let Uc : Opens ColumnIncidence := FUc.obj V
    have hqP : ∀ q : Uc, columnProjection q.val ∈ FUn.obj P := fun q => by
      obtain ⟨a', haV, ha'⟩ := q.property
      refine ⟨h.symm a', ?_, ?_⟩
      · show h (h.symm a') ∈ V
        have := h.apply_symm_apply a'
        exact this ▸ haV
      · show columnProjection a'.val = columnProjection q.val
        rw [← ha']; rfl
    let sf : Uc → ℂ := fun q => t.val ⟨columnProjection q.val, hqP q⟩
    have hmat : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Mat) 1 (fun q : ColumnIncidence => q.val.1.val) :=
      contMDiff_fst.comp columnInclusion_holomorphic
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 sf := by
      intro y
      obtain ⟨W, hW, hyW, g, hg, he⟩ := t.property ⟨columnProjection y.val, hqP y⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : Uc => g y'.val.val.1.val) y :=
        ((hg.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((hmat y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : Uc | y'.val.val.1.val ∈ W} :=
        hW.preimage (hmat.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨columnProjection y'.val, hqP y'⟩ hy').symm
    exact ⟨by exact ⟨sf, contMDiff_infty_of_one hsm⟩, rfl⟩

/-- The annular isomorphism of the row resolution, from the node side. -/
def annularRowIso (a b : ℝ) (ha : 0 < a) : {e : ReducedAnalytic.EvaluatedIso
    (nodeEvaluated.restrict (nodeAnnulus a b))
    ((ReducedAnalytic.manifoldEvaluated (incidenceAtlas true)).restrict (radialAnnulus true a b)) //
      ∀ A, e.iso.hom.base A = annularHomeo true a b ha A} := by
  classical
  let mA := restrictModel (subsetModel {A : Mat | A.det = 0} : FunctionModel nodeEvaluated)
    (nodeAnnulus a b)
  let mB := restrictModel (manifoldModel rowAtlas) (radialAnnulus true a b)
  let h := annularHomeo true a b ha
  let T := rowColumnHomeo
  let FUc : Opens ((manifoldEvaluated rowAtlas).restrict (radialAnnulus true a b)).Space ⥤
      Opens (manifoldEvaluated rowAtlas).Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((radialAnnulus true a b).isOpen.isOpenEmbedding_subtypeVal
        (X := (manifoldEvaluated rowAtlas).Space)).isOpenMap
  let FUn : Opens (nodeEvaluated.restrict (nodeAnnulus a b)).Space ⥤ Opens nodeEvaluated.Space :=
    IsOpenMap.functor (f := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
      ((nodeAnnulus a b).isOpen.isOpenEmbedding_subtypeVal (X := nodeEvaluated.Space)).isOpenMap
  refine ⟨EvaluatedIso.ofModels mA mB h ?_ ?_, fun _ => rfl⟩
  · intro V s
    let := rowAtlas.charts
    let _ := columnAtlas.charts
    have := columnAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeAnnulus a b)).Space)
      (Y := ((manifoldEvaluated rowAtlas).restrict (radialAnnulus true a b)).Space) h).hom).obj V
    let Ur : Opens RowIncidence := FUc.obj V
    let f : Ur → ℂ := (manifoldModel rowAtlas).val Ur s
    have hf : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 f := by
      have h' : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ∞ f := s.2
      exact h'.of_le (by exact_mod_cast le_top)
    let Uc : Opens ColumnIncidence := ⟨T.symm ⁻¹' Ur, Ur.isOpen.preimage T.symm.continuous⟩
    let fc : Uc → ℂ := fun q => f ⟨T.symm q.val, q.property⟩
    have hfc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 fc := by
      have := rowAtlas.manifold
      have hTs : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 T.symm := rowColumnHomeo_bihol.2
      have hρ : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
          (fun q : Uc => (⟨T.symm q.val, q.property⟩ : Ur)) :=
        (ComplexManifold.holomorphic_into_open_iff Ur _).2 (hTs.comp contMDiff_subtype_val)
      exact hf.comp hρ
    have hz0 : ∀ z : FUn.obj P, z.val.val ≠ 0 := fun z => by
      obtain ⟨a', _, ha'⟩ := z.property
      rw [← ha']; exact nodeAnnulus_ne_zero ha a'
    have hzU : ∀ z : FUn.obj P, rowLiftOf z.val (hz0 z) ∈ Ur := fun z => by
      obtain ⟨a', haP, ha'⟩ := z.property
      have hz : z.val ∈ nodeAnnulus a b := ha' ▸ a'.property
      have : a' = ⟨z.val, hz⟩ := Subtype.ext ha'
      subst this
      exact ⟨h ⟨z.val, hz⟩, haP, rfl⟩
    have hzc : ∀ z : FUn.obj P, columnLiftOf (nodeTranspose z.val)
        (nodeTranspose_ne_zero (hz0 z)) ∈ Uc := fun z => by
      have e1 := rowLiftOf_eq z.val (hz0 z)
      show T.symm _ ∈ Ur
      exact e1 ▸ hzU z
    let tf : FUn.obj P → ℂ := fun z => f ⟨rowLiftOf z.val (hz0 z), hzU z⟩
    have htf : tf ∈ sectionRing {A : Mat | A.det = 0} (FUn.obj P) := fun z => by
      obtain ⟨W, hW, hzW, g, hg, he⟩ := node_localExtension Uc fc hfc (nodeTranspose z.val)
        (nodeTranspose_ne_zero (hz0 z)) (hzc z)
      refine ⟨transposeCLM ⁻¹' W, hW.preimage transposeCLM.continuous, hzW, g ∘ transposeCLM,
        hg.comp (transposeCLM.contDiff.of_le le_top).contDiffOn (fun _ h => h), fun z' hz' => ?_⟩
      have := he (nodeTranspose z'.val) (nodeTranspose_ne_zero (hz0 z')) (hzc z') hz'
      refine this.trans (congrArg f (Subtype.ext ?_))
      exact (rowLiftOf_eq z'.val (hz0 z')).symm
    exact ⟨⟨tf, htf⟩, rfl⟩
  · intro V t
    let := rowAtlas.charts
    have := rowAtlas.manifold
    let P := (Opens.map (TopCat.isoOfHomeo (X := (nodeEvaluated.restrict (nodeAnnulus a b)).Space)
      (Y := ((manifoldEvaluated rowAtlas).restrict (radialAnnulus true a b)).Space) h).hom).obj V
    let Ur : Opens RowIncidence := FUc.obj V
    have hqP : ∀ q : Ur, rowProjection q.val ∈ FUn.obj P := fun q => by
      obtain ⟨a', haV, ha'⟩ := q.property
      refine ⟨h.symm a', ?_, ?_⟩
      · show h (h.symm a') ∈ V
        have := h.apply_symm_apply a'
        exact this ▸ haV
      · show rowProjection a'.val = rowProjection q.val
        rw [← ha']; rfl
    let sf : Ur → ℂ := fun q => t.val ⟨rowProjection q.val, hqP q⟩
    have hsm : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 sf := by
      intro y
      obtain ⟨W, hW, hyW, g, hg, he⟩ := t.property ⟨rowProjection y.val, hqP y⟩
      have hc' : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (fun y' : Ur => g y'.val.val.1.val) y :=
        ((hg.contDiffAt (hW.mem_nhds hyW)).contMDiffAt).comp y
          ((rowMatrix_holomorphic y.val).comp y (contMDiff_subtype_val y))
      refine hc'.congr_of_eventuallyEq ?_
      have hO : IsOpen {y' : Ur | y'.val.val.1.val ∈ W} :=
        hW.preimage (rowMatrix_holomorphic.continuous.comp continuous_subtype_val)
      filter_upwards [hO.mem_nhds hyW] with y' hy'
      exact (he ⟨rowProjection y'.val, hqP y'⟩ hy').symm
    exact ⟨by exact ⟨sf, contMDiff_infty_of_one hsm⟩, rfl⟩

/-- On annuli the projection of a resolution is an isomorphism of reduced spaces. -/
def annularProjectionIso (row : Bool) (a b : ℝ) (ha : 0 < a) (_hab : a < b) :
    {e : ReducedAnalytic.EvaluatedIso
      ((ReducedAnalytic.manifoldEvaluated (incidenceAtlas row)).restrict (radialAnnulus row a b))
      (nodeEvaluated.restrict (nodeAnnulus a b)) //
      (∀ x, (e.iso.hom.base x).val = incidenceProjection row x.val) ∧
      ∀ A, ∃ h : A.val.val ≠ 0, (e.iso.inv.base A).val = incidenceInverse row A.val h} := by
  have key : ∀ (e : ReducedAnalytic.EvaluatedIso (nodeEvaluated.restrict (nodeAnnulus a b))
      ((ReducedAnalytic.manifoldEvaluated (incidenceAtlas row)).restrict (radialAnnulus row a b))),
      (∀ A, e.iso.hom.base A = annularHomeo row a b ha A) →
      (∀ x, (e.symm.iso.hom.base x).val = incidenceProjection row x.val) ∧
      ∀ A, ∃ h : A.val.val ≠ 0, (e.symm.iso.inv.base A).val = incidenceInverse row A.val h := by
    intro e he
    refine ⟨fun x => ?_, fun A => ⟨nodeAnnulus_ne_zero ha A, ?_⟩⟩
    · have h0 : e.iso.hom.base (e.iso.inv.base x) = x := e.inv_hom_base x
      have h1 : annularHomeo row a b ha (e.iso.inv.base x) = x := (he _).symm.trans h0
      have h2 : e.iso.inv.base x = (annularHomeo row a b ha).symm x := by
        apply (annularHomeo row a b ha).injective
        rw [h1]
        exact ((annularHomeo row a b ha).apply_symm_apply x).symm
      show (e.iso.inv.base x).val = _
      rw [h2]; rfl
    · show (e.iso.hom.base A).val = _
      rw [he]; rfl
  cases row
  · obtain ⟨e, he⟩ := annularColumnIso a b ha
    exact ⟨e.symm, key e he⟩
  · obtain ⟨e, he⟩ := annularRowIso a b ha
    exact ⟨e.symm, key e he⟩

end AnnularIso'

section HalfSpaceCharts

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y]

/-- A local half-space parametrization of a subset `S` of a manifold: a diffeomorphism between an
open subset of the manifold and an open subset of `ℝ⁶` carrying `S` to the half space. -/
structure HalfParam (S : Set Y) where
  W : Set Y
  O : Set (RModel 6)
  A : Y → RModel 6
  B : RModel 6 → Y
  hW : IsOpen W
  hO : IsOpen O
  mapsA : MapsTo A W O
  mapsB : MapsTo B O W
  leftAB : ∀ y ∈ W, B (A y) = y
  rightAB : ∀ v ∈ O, A (B v) = v
  smA : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, RModel 6) ∞ A W
  smB : ContMDiffOn 𝓘(ℝ, RModel 6) 𝓘(ℝ, F) ∞ B O
  half : ∀ y ∈ W, y ∈ S ↔ 0 ≤ A y 0

variable {S : Set Y}

theorem halfSpace_symm_val {v : RModel 6} (hv : 0 ≤ v 0) : ((𝓡∂ 6).symm v).val = v := by
  have : v ∈ range (𝓡∂ 6) := by rw [range_modelWithCornersEuclideanHalfSpace]; exact hv
  exact (𝓡∂ 6).right_inv this

/-- The chart of a half-space parametrization. -/
def HalfParam.chart (P : HalfParam (F := F) S) (s0 : S) : OpenPartialHomeomorph S (EuclideanHalfSpace 6) where
  toFun y := (𝓡∂ 6).symm (P.A y)
  invFun z := by
    classical
    exact if h : P.B z.val ∈ S then ⟨P.B z.val, h⟩ else s0
  source := {y | y.val ∈ P.W}
  target := {z | z.val ∈ P.O}
  map_source' y hy := by
    show ((𝓡∂ 6).symm (P.A y.val)).val ∈ P.O
    rw [halfSpace_symm_val ((P.half y.val hy).1 y.property)]
    exact P.mapsA hy
  map_target' z hz := by
    classical
    have hB : P.B z.val ∈ S := (P.half _ (P.mapsB hz)).2 (by rw [P.rightAB _ hz]; exact z.property)
    show (if h : P.B z.val ∈ S then (⟨P.B z.val, h⟩ : S) else s0).val ∈ P.W
    rw [dif_pos hB]; exact P.mapsB hz
  left_inv' y hy := by
    classical
    have hv := halfSpace_symm_val ((P.half y.val hy).1 y.property)
    show (if h : P.B ((𝓡∂ 6).symm (P.A y.val)).val ∈ S then
      (⟨P.B ((𝓡∂ 6).symm (P.A y.val)).val, h⟩ : S) else s0) = y
    have hb : P.B ((𝓡∂ 6).symm (P.A y.val)).val = y.val := by rw [hv, P.leftAB _ hy]
    have hmem : P.B ((𝓡∂ 6).symm (P.A y.val)).val ∈ S := by rw [hb]; exact y.property
    rw [dif_pos hmem]
    exact Subtype.ext hb
  right_inv' z hz := by
    classical
    have hB : P.B z.val ∈ S := (P.half _ (P.mapsB hz)).2 (by rw [P.rightAB _ hz]; exact z.property)
    show (𝓡∂ 6).symm (P.A (if h : P.B z.val ∈ S then (⟨P.B z.val, h⟩ : S) else s0).val) = z
    rw [dif_pos hB]
    show (𝓡∂ 6).symm (P.A (P.B z.val)) = z
    rw [P.rightAB _ hz]
    exact (𝓡∂ 6).left_inv z
  open_source := P.hW.preimage continuous_subtype_val
  open_target := P.hO.preimage continuous_subtype_val
  continuousOn_toFun := by
    refine (𝓡∂ 6).continuous_symm.comp_continuousOn ?_
    exact P.smA.continuousOn.comp continuous_subtype_val.continuousOn (fun y hy => hy)
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (fun z : {z : EuclideanHalfSpace 6 | z.val ∈ P.O} =>
        (if h : P.B z.val.val ∈ S then (⟨P.B z.val.val, h⟩ : S) else s0)) =
        fun z => ⟨P.B z.val.val, (P.half _ (P.mapsB z.property)).2
          (by rw [P.rightAB _ z.property]; exact z.val.property)⟩ := by
      funext z
      rw [dif_pos]
    show Continuous (fun z : {z : EuclideanHalfSpace 6 | z.val ∈ P.O} =>
        (if h : P.B z.val.val ∈ S then (⟨P.B z.val.val, h⟩ : S) else s0))
    rw [e]
    refine Continuous.subtype_mk ?_ _
    exact P.smB.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun z => z.property)

end HalfSpaceCharts

section HalfSpaceManifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y] {S : Set Y}

/-- The charted space defined by a choice of half-space parametrizations. -/
@[instance_reducible]
def halfCharts (paramAt : S → HalfParam (F := F) S) (hmem : ∀ x, x.val ∈ (paramAt x).W) :
    ChartedSpace (EuclideanHalfSpace 6) S where
  atlas := range (fun x => (paramAt x).chart x)
  chartAt x := (paramAt x).chart x
  mem_chart_source x := hmem x
  chart_mem_atlas x := ⟨x, rfl⟩

theorem halfParam_mem (P : HalfParam (F := F) S) {v : RModel 6} (hv : v ∈ P.O) (h0 : 0 ≤ v 0) :
    P.B v ∈ S :=
  (P.half _ (P.mapsB hv)).2 (by rw [P.rightAB _ hv]; exact h0)

theorem halfParam_chart_symm_val (P : HalfParam (F := F) S) (s0 : S) {v : RModel 6} (hv : v ∈ P.O)
    (h0 : 0 ≤ v 0) : ((P.chart s0).symm ((𝓡∂ 6).symm v)).val = P.B v := by
  classical
  have e : ((𝓡∂ 6).symm v).val = v := halfSpace_symm_val h0
  show (if h : P.B ((𝓡∂ 6).symm v).val ∈ S then (⟨P.B ((𝓡∂ 6).symm v).val, h⟩ : S) else s0).val = _
  rw [dif_pos (by rw [e]; exact halfParam_mem P hv h0)]
  show P.B ((𝓡∂ 6).symm v).val = P.B v
  rw [e]

theorem halfParam_chart_apply (P : HalfParam (F := F) S) (s0 : S) {y : S} (hy : y.val ∈ P.W) :
    (𝓡∂ 6) (P.chart s0 y) = P.A y.val :=
  halfSpace_symm_val ((P.half y.val hy).1 y.property)

theorem halfCharts_isManifold (paramAt : S → HalfParam (F := F) S) (hmem : ∀ x, x.val ∈ (paramAt x).W) :
    letI := halfCharts paramAt hmem
    IsManifold (𝓡∂ 6) ∞ S := by
  let := halfCharts paramAt hmem
  refine isManifold_of_contDiffOn (𝓡∂ 6) ∞ S ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  set P := paramAt x
  set Q := paramAt x'
  have hT : ContDiffOn ℝ ∞ (Q.A ∘ P.B) (P.O ∩ P.B ⁻¹' Q.W) := by
    have h := Q.smA.comp (P.smB.mono inter_subset_left) (fun v hv => hv.2)
    exact (contMDiffOn_iff_contDiffOn).1 h
  refine hT.congr_mono (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨⟨hvt, hvs⟩, hvr⟩ := hv
    have h0 : 0 ≤ v 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hvr; exact hvr
    have hvO : v ∈ P.O := by
      have : ((𝓡∂ 6).symm v).val ∈ P.O := hvt
      rwa [halfSpace_symm_val h0] at this
    have hb := halfParam_chart_symm_val P x hvO h0
    have hQ : ((P.chart x).symm ((𝓡∂ 6).symm v)).val ∈ Q.W := hvs
    show (𝓡∂ 6) (Q.chart x' ((P.chart x).symm ((𝓡∂ 6).symm v))) = Q.A (P.B v)
    rw [halfParam_chart_apply Q x' hQ, hb]
  · obtain ⟨⟨hvt, hvs⟩, hvr⟩ := hv
    have h0 : 0 ≤ v 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hvr; exact hvr
    have hvO : v ∈ P.O := by
      have : ((𝓡∂ 6).symm v).val ∈ P.O := hvt
      rwa [halfSpace_symm_val h0] at this
    have hb := halfParam_chart_symm_val P x hvO h0
    have hQ : ((P.chart x).symm ((𝓡∂ 6).symm v)).val ∈ Q.W := hvs
    refine ⟨hvO, ?_⟩
    show P.B v ∈ Q.W
    rw [← hb]; exact hQ

theorem halfCharts_val_smooth [IsManifold 𝓘(ℝ, F) ∞ Y] (paramAt : S → HalfParam (F := F) S)
    (hmem : ∀ x, x.val ∈ (paramAt x).W) :
    letI := halfCharts paramAt hmem
    ContMDiff (𝓡∂ 6) 𝓘(ℝ, F) ∞ (Subtype.val : S → Y) := by
  let := halfCharts paramAt hmem
  have := halfCharts_isManifold paramAt hmem
  intro x
  set P := paramAt x
  have hc : ContMDiffAt (𝓡∂ 6) 𝓘(ℝ, RModel 6) ∞ (extChartAt (𝓡∂ 6) x) x := contMDiffAt_extChartAt
  have hsrc : (P.chart x).source ∈ 𝓝 x := (P.chart x).open_source.mem_nhds (hmem x)
  have hB : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, F) ∞ P.B ((𝓡∂ 6) (P.chart x x)) := by
    rw [halfParam_chart_apply P x (hmem x)]
    exact P.smB.contMDiffAt (P.hO.mem_nhds (P.mapsA (hmem x)))
  refine (hB.comp x hc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with y hy
  show y.val = P.B ((𝓡∂ 6) (P.chart x y))
  rw [halfParam_chart_apply P x hy, P.leftAB _ hy]

theorem halfCharts_val_injective [IsManifold 𝓘(ℝ, F) ∞ Y] (paramAt : S → HalfParam (F := F) S)
    (hmem : ∀ x, x.val ∈ (paramAt x).W) (x : S) :
    letI := halfCharts paramAt hmem
    Injective (mfderiv (𝓡∂ 6) 𝓘(ℝ, F) (Subtype.val : S → Y) x) := by
  let := halfCharts paramAt hmem
  have := halfCharts_isManifold paramAt hmem
  set P := paramAt x
  have hsrc : (P.chart x).source ∈ 𝓝 x := (P.chart x).open_source.mem_nhds (hmem x)
  refine mfderiv_injective_of_comp (h := extChartAt (𝓡∂ 6) x)
    ((halfCharts_val_smooth paramAt hmem x).mdifferentiableAt (by simp))
    ((P.smA.contMDiffAt (P.hW.mem_nhds (hmem x))).mdifferentiableAt (by simp)) ?_ ?_
  · filter_upwards [hsrc] with y hy
    show P.A y.val = (𝓡∂ 6) (P.chart x y)
    rw [halfParam_chart_apply P x hy]
  · rw [mfderiv_extChartAt_self]
    exact fun _ _ h => h

end HalfSpaceManifold

section SplitCoordinates

/-- `ℝ⁶ = ℝ × ℝ⁵`, splitting off the first coordinate. -/
def splitLinear : RModel 6 ≃ₗ[ℝ] ℝ × RModel 5 where
  toFun v := (v 0, WithLp.toLp 2 (fun i => v i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.1 (fun i => p.2 i))
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp
  left_inv v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    ext <;> simp

/-- The splitting as a continuous linear equivalence `ℝ × ℝ⁵ ≃ ℝ⁶`. -/
def splitEquiv : (ℝ × RModel 5) ≃L[ℝ] RModel 6 := splitLinear.symm.toContinuousLinearEquiv

theorem splitEquiv_zero (p : ℝ × RModel 5) : splitEquiv p 0 = p.1 := by
  simp [splitEquiv, splitLinear]

theorem splitEquiv_symm_fst (v : RModel 6) : (splitEquiv.symm v).1 = v 0 := rfl

/-- A linear identification `ℂ³ ≃ ℝ⁶`. -/
def realSix : (Fin 3 → ℂ) ≃L[ℝ] RModel 6 :=
  (LinearEquiv.ofFinrankEq (Fin 3 → ℂ) (RModel 6) (by rw [finrank_threeC]; simp)).toContinuousLinearEquiv

/-- `v ↦ v` with the first coordinate exponentiated. -/
def expFirst (v : RModel 6) : RModel 6 := splitEquiv (Real.exp (splitEquiv.symm v).1, (splitEquiv.symm v).2)

/-- `v ↦ v` with the logarithm of the first coordinate. -/
def logFirst (v : RModel 6) : RModel 6 := splitEquiv (Real.log (splitEquiv.symm v).1, (splitEquiv.symm v).2)

theorem expFirst_zero (v : RModel 6) : expFirst v 0 = Real.exp (v 0) := by
  rw [expFirst, splitEquiv_zero]; rfl

theorem logFirst_expFirst (v : RModel 6) : logFirst (expFirst v) = v := by
  simp [logFirst, expFirst]

theorem expFirst_logFirst {v : RModel 6} (hv : 0 < v 0) : expFirst (logFirst v) = v := by
  simp only [expFirst, logFirst, ContinuousLinearEquiv.symm_apply_apply]
  rw [Real.exp_log (by rw [splitEquiv_symm_fst]; exact hv)]
  simp

theorem contDiff_expFirst : ContDiff ℝ ∞ expFirst :=
  splitEquiv.contDiff.comp ((Real.contDiff_exp.comp (contDiff_fst.comp splitEquiv.symm.contDiff)).prodMk
    (contDiff_snd.comp splitEquiv.symm.contDiff))

theorem contDiffOn_logFirst : ContDiffOn ℝ ∞ logFirst {v | 0 < v 0} := by
  refine splitEquiv.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_
    (contDiff_snd.comp splitEquiv.symm.contDiff).contDiffOn)
  refine Real.contDiffOn_log.comp (contDiff_fst.comp splitEquiv.symm.contDiff).contDiffOn ?_
  intro v hv
  show (splitEquiv.symm v).1 ≠ 0
  rw [splitEquiv_symm_fst]; exact ne_of_gt hv

end SplitCoordinates

section InteriorParam

theorem isOpen_firstPos : IsOpen {v : RModel 6 | 0 < v 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous

/-- The half-space parametrization around an interior point of the closed disc bundle. -/
def interiorParam (row : Bool) (r : ℝ) (y0 : Incidence row) :
    letI := (incidenceAtlas row).charts
    HalfParam (F := Fin 3 → ℂ) (closedDisc row r) :=
  letI := (incidenceAtlas row).charts
  have := incidence_realManifold row
  let c := chartAt (Fin 3 → ℂ) y0
  { W := c.source ∩ openDisc row r
    O := {v | 0 < v 0 ∧ realSix.symm (logFirst v) ∈ c.target ∧ c.symm (realSix.symm (logFirst v)) ∈ openDisc row r}
    A := fun y => expFirst (realSix (c y))
    B := fun v => c.symm (realSix.symm (logFirst v))
    hW := c.open_source.inter (openDisc row r).isOpen
    hO := by
      have h1 : ContinuousOn (fun v => realSix.symm (logFirst v)) {v : RModel 6 | 0 < v 0} :=
        realSix.symm.continuous.comp_continuousOn contDiffOn_logFirst.continuousOn
      have h2 : IsOpen (c.target ∩ c.symm ⁻¹' (openDisc row r)) :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target (openDisc row r).isOpen
      have := h1.isOpen_inter_preimage isOpen_firstPos h2
      convert this using 1
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      tauto
    mapsA := fun y hy => by
      refine ⟨by rw [expFirst_zero]; exact Real.exp_pos _, ?_, ?_⟩
      · show realSix.symm (logFirst (expFirst (realSix (c y)))) ∈ c.target
        rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply]; exact c.map_source hy.1
      · show c.symm (realSix.symm (logFirst (expFirst (realSix (c y))))) ∈ openDisc row r
        rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply, c.left_inv hy.1]; exact hy.2
    mapsB := fun v hv => ⟨c.map_target hv.2.1, hv.2.2⟩
    leftAB := fun y hy => by
      show c.symm (realSix.symm (logFirst (expFirst (realSix (c y))))) = y
      rw [logFirst_expFirst, ContinuousLinearEquiv.symm_apply_apply, c.left_inv hy.1]
    rightAB := fun v hv => by
      show expFirst (realSix (c (c.symm (realSix.symm (logFirst v))))) = v
      rw [c.right_inv hv.2.1, ContinuousLinearEquiv.apply_symm_apply, expFirst_logFirst hv.1]
    smA := by
      have hc : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ c c.source := contMDiffOn_chart
      exact ((contDiff_expFirst.comp realSix.contDiff).contMDiff.comp_contMDiffOn hc).mono
        inter_subset_left
    smB := by
      have hc : ContMDiffOn 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ c.symm c.target := contMDiffOn_chart_symm
      have hl : ContMDiffOn 𝓘(ℝ, RModel 6) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun v => realSix.symm (logFirst v))
          {v | 0 < v 0} :=
        (realSix.symm.contDiff.comp_contDiffOn contDiffOn_logFirst).contMDiffOn
      exact hc.comp (hl.mono fun v hv => hv.1) (fun v hv => hv.2.1)
    half := fun y hy => by
      have h1 : y ∈ closedDisc row r := le_of_lt (show incidenceNorm row y < r from hy.2)
      have h2 : 0 ≤ expFirst (realSix (c y)) 0 := by rw [expFirst_zero]; exact (Real.exp_pos _).le
      exact ⟨fun _ => h2, fun _ => h1⟩ }

end InteriorParam

section CollarParam

/-- The half-space parametrization around a boundary point of the closed disc bundle. -/
def collarParam (row : Bool) (r : ℝ) (hr : 0 < r) (q0 : discBoundary row r) :
    letI := (incidenceAtlas row).charts
    HalfParam (F := Fin 3 → ℂ) (closedDisc row r) := by
  classical
  letI := (incidenceAtlas row).charts
  have := incidence_realManifold row
  letI := (discBoundaryAtlas row r hr).charts
  have := (discBoundaryAtlas row r hr).smooth
  letI iI : ChartedSpace ℝ (Set.Ioo (-(r/2)) (r/2)) :=
    inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-(r/2)) (r/2),isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
  letI iP : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-(r/2)) (r/2)) :=
    prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-(r/2)) (r/2))
  let E := (radialCollar row r (r/2) hr (half_pos hr) (half_lt_self hr))
  let e := E.val
  let U := radialAnnulus row (r - r/2) (r + r/2)
  let ψ := chartAt (RModel 5) q0
  have hI0 : (0 : ℝ) ∈ Set.Ioo (-(r/2)) (r/2) := ⟨by linarith, by linarith⟩
  have hIneg : ∀ t : ℝ, t ∈ Set.Ioo (-(r/2)) (r/2) → -t ∈ Set.Ioo (-(r/2)) (r/2) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let A : Incidence row → RModel 6 := fun y =>
    if h : y ∈ U then splitEquiv (-(e.symm ⟨y,h⟩).2.val, ψ (e.symm ⟨y,h⟩).1) else 0
  let τ : RModel 6 → Set.Ioo (-(r/2)) (r/2) := fun v =>
    if h : -(splitEquiv.symm v).1 ∈ Set.Ioo (-(r/2)) (r/2) then ⟨-(splitEquiv.symm v).1, h⟩ else ⟨0, hI0⟩
  let σ : RModel 6 → discBoundary row r × Set.Ioo (-(r/2)) (r/2) := fun v =>
    (ψ.symm (splitEquiv.symm v).2, τ v)
  let B : RModel 6 → Incidence row := fun v => (e (σ v)).val
  have hAz : ∀ z : U, A z.val = splitEquiv (-(e.symm z).2.val, ψ (e.symm z).1) := fun z => by
    simp only [A, dif_pos z.property]; rfl
  let O : Set (RModel 6) := {v | (splitEquiv.symm v).1 ∈ Set.Ioo (-(r/2)) (r/2) ∧ (splitEquiv.symm v).2 ∈ ψ.target}
  have hτ : ∀ v ∈ O, (τ v).val = -(splitEquiv.symm v).1 := fun v hv => by
    simp only [τ, dif_pos (hIneg _ hv.1)]
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage (continuous_fst.comp splitEquiv.symm.continuous)).inter
      (ψ.open_target.preimage (continuous_snd.comp splitEquiv.symm.continuous))
  refine
    { W := Subtype.val '' {z : U | (e.symm z).1 ∈ ψ.source}
      O := O
      A := A
      B := B
      hW := U.isOpen.isOpenMap_subtype_val _
        (ψ.open_source.preimage (continuous_fst.comp e.symm.continuous))
      hO := hO
      mapsA := ?_
      mapsB := ?_
      leftAB := ?_
      rightAB := ?_
      smA := ?_
      smB := ?_
      half := ?_ }
  · rintro _ ⟨z, hz, rfl⟩
    rw [hAz]
    refine ⟨?_, ?_⟩
    · show (splitEquiv.symm (splitEquiv _)).1 ∈ _
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact hIneg _ (e.symm z).2.property
    · show (splitEquiv.symm (splitEquiv _)).2 ∈ _
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact ψ.map_source hz
  · intro v hv
    refine ⟨e (σ v), ?_, rfl⟩
    show (e.symm (e (σ v))).1 ∈ ψ.source
    rw [Diffeomorph.symm_apply_apply]
    exact ψ.map_target hv.2
  · rintro _ ⟨z, hz, rfl⟩
    have hv : A z.val ∈ O := by
      rw [hAz]
      refine ⟨?_, ?_⟩
      · show (splitEquiv.symm (splitEquiv _)).1 ∈ _
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact hIneg _ (e.symm z).2.property
      · show (splitEquiv.symm (splitEquiv _)).2 ∈ _
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact ψ.map_source hz
    have hσ : σ (A z.val) = e.symm z := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show ψ.symm (splitEquiv.symm (A z.val)).2 = _
        rw [hAz, ContinuousLinearEquiv.symm_apply_apply]; exact ψ.left_inv hz
      · rw [hτ _ hv, hAz, ContinuousLinearEquiv.symm_apply_apply, neg_neg]
    show (e (σ (A z.val))).val = z.val
    rw [hσ, Diffeomorph.apply_symm_apply]
  · intro v hv
    have hU : B v ∈ U := (e (σ v)).property
    have he : (⟨B v, hU⟩ : U) = e (σ v) := rfl
    show A (B v) = v
    have h1 := hAz ⟨B v, hU⟩
    rw [h1, he, Diffeomorph.symm_apply_apply]
    show splitEquiv (-(τ v).val, ψ (ψ.symm (splitEquiv.symm v).2)) = v
    rw [hτ v hv, neg_neg, ψ.right_inv hv.2]
    exact splitEquiv.apply_symm_apply v
  · have hfst : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, RModel 5) ∞
        (Prod.fst : discBoundary row r × Set.Ioo (-(r/2)) (r/2) → discBoundary row r) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : discBoundary row r × Set.Ioo (-(r/2)) (r/2) => -p.2.val) := by
      have hI : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Set.Ioo (-(r/2)) (r/2) → ℝ) :=
        contMDiff_subtype_val (U := (⟨Set.Ioo (-(r/2)) (r/2),isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      have h2 : ContMDiff 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, ℝ) ∞
          (fun p : discBoundary row r × Set.Ioo (-(r/2)) (r/2) => p.2.val) := by
        rw [modelWithCornersSelf_prod]; exact hI.comp contMDiff_snd
      exact (contDiff_neg (𝕜 := ℝ)).contMDiff.comp h2
    rintro _ ⟨z, hz, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (U := U)]
    have hψ : ContMDiffAt 𝓘(ℝ, RModel 5) 𝓘(ℝ, RModel 5) ∞ ψ (e.symm z).1 :=
      contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hz)
    have hG : ContMDiffAt 𝓘(ℝ, RModel 5 × ℝ) 𝓘(ℝ, RModel 6) ∞
        (fun p : discBoundary row r × Set.Ioo (-(r/2)) (r/2) => splitEquiv (-p.2.val, ψ p.1)) (e.symm z) :=
      splitEquiv.contDiff.contMDiff.contMDiffAt.comp _ ((hsnd _).prodMk_space (hψ.comp _ (hfst _)))
    have e1 : (fun x : U => A x.val) =
        (fun p : discBoundary row r × Set.Ioo (-(r/2)) (r/2) => splitEquiv (-p.2.val, ψ p.1)) ∘ e.symm :=
      funext hAz
    rw [e1]
    exact hG.comp z (e.symm.contMDiff z)
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    have hψs : ContMDiffAt 𝓘(ℝ, RModel 5) 𝓘(ℝ, RModel 5) ∞ ψ.symm (splitEquiv.symm v).2 :=
      contMDiffOn_chart_symm.contMDiffAt (ψ.open_target.mem_nhds hv.2)
    have h1 : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, RModel 5) ∞ (fun v => ψ.symm (splitEquiv.symm v).2) v :=
      hψs.comp v ((contDiff_snd.comp splitEquiv.symm.contDiff).contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, ℝ) ∞ τ v := by
      rw [real_contMDiffAt_into_open (U := (⟨Set.Ioo (-(r/2)) (r/2),isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))]
      refine ((contDiff_fst.comp splitEquiv.symm.contDiff).neg.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hv] with w hw
      exact hτ w hw
    have hσ : ContMDiffAt 𝓘(ℝ, RModel 6) 𝓘(ℝ, RModel 5 × ℝ) ∞ σ v := by
      rw [modelWithCornersSelf_prod (E := RModel 5) (F := ℝ)]
      exact h1.prodMk h2
    exact (contMDiff_subtype_val _).comp v ((e.contMDiff _).comp v hσ)
  · rintro _ ⟨z, hz, rfl⟩
    have h := E.property.2.2.1 (e.symm z)
    rw [Diffeomorph.apply_symm_apply] at h
    rw [h, hAz, splitEquiv_zero]
    constructor <;> intro h' <;> linarith

end CollarParam

section DiscStructure

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y] {S : Set Y}

/-- The first basis vector of `ℝ⁶`. -/
def firstVec : RModel 6 := splitEquiv (1, 0)

theorem halfParam_boundary_iff (P : HalfParam (F := F) S) {y : Y} (hy : y ∈ P.W) :
    P.A y 0 = 0 ↔ y ∈ S ∧ y ∈ closure Sᶜ := by
  constructor
  · intro h0
    refine ⟨(P.half y hy).2 h0.ge, ?_⟩
    set v := P.A y
    have hv : v ∈ P.O := P.mapsA hy
    let c : ℝ → RModel 6 := fun t => v - t • firstVec
    have hc : Continuous c := continuous_const.sub (continuous_id.smul continuous_const)
    have hc0 : c 0 = v := by simp [c]
    have hcO : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ P.O := hc.continuousAt.preimage_mem_nhds (by
      rw [hc0]; exact P.hO.mem_nhds hv)
    have hlim : Filter.Tendsto (fun t => P.B (c t)) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have hB : ContinuousAt P.B v := P.smB.continuousOn.continuousAt (P.hO.mem_nhds hv)
      have : Filter.Tendsto (fun t => P.B (c t)) (𝓝 (0 : ℝ)) (𝓝 (P.B v)) := by
        have h2 := hc.tendsto 0
        rw [hc0] at h2
        exact hB.tendsto.comp h2
      rw [P.leftAB y hy] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcO] with t ht htO
    intro hS
    have h1 := (P.half _ (P.mapsB htO)).1 hS
    rw [P.rightAB _ htO] at h1
    have : c t 0 = -t := by
      simp only [c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, firstVec, splitEquiv_zero]
      rw [show v 0 = 0 from h0]; ring
    rw [this] at h1
    have : (0 : ℝ) < t := ht
    linarith
  · rintro ⟨hS, hcl⟩
    have h1 := (P.half y hy).1 hS
    by_contra hne
    have hpos : 0 < P.A y 0 := lt_of_le_of_ne h1 (Ne.symm hne)
    have hA : ContinuousOn (fun y => P.A y 0) P.W :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn P.smA.continuousOn
    have hU : IsOpen (P.W ∩ (fun y => P.A y 0) ⁻¹' Set.Ioi 0) := hA.isOpen_inter_preimage P.hW isOpen_Ioi
    have hsub : P.W ∩ (fun y => P.A y 0) ⁻¹' Set.Ioi 0 ⊆ S := fun y' hy' => (P.half y' hy'.1).2 (le_of_lt hy'.2)
    obtain ⟨z, hz, hzc⟩ := mem_closure_iff.1 hcl _ hU ⟨hy, hpos⟩
    exact hzc (hsub hz)

end DiscStructure

section DiscTopology

theorem closedDisc_closure_compl_iff (row : Bool) {r : ℝ} (hr : 0 < r) {x : Incidence row}
    (hx : x ∈ closedDisc row r) : x ∈ closure (closedDisc row r)ᶜ ↔ incidenceNorm row x = r := by
  constructor
  · intro hcl
    by_contra hne
    have hlt : incidenceNorm row x < r := lt_of_le_of_ne hx hne
    obtain ⟨z, hz, hzc⟩ := mem_closure_iff.1 hcl _ (openDisc row r).isOpen hlt
    exact hzc (le_of_lt (show incidenceNorm row z < r from hz))
  · intro h
    have hc : Continuous fun t : ℝ => scaleIncidence row (1 + t) x :=
      continuous_scaleIncidence_comp row (continuous_const.add continuous_id) continuous_const
    have hlim : Filter.Tendsto (fun t : ℝ => scaleIncidence row (1 + t) x) (𝓝[>] 0) (𝓝 x) := by
      have := hc.tendsto 0
      simp only [add_zero, scaleIncidence_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show ¬ incidenceNorm row (scaleIncidence row (1 + t) x) ≤ r
    have ht' : (0 : ℝ) < t := ht
    rw [incidenceNorm_scale, h, abs_of_pos (by linarith)]
    nlinarith

theorem isClosed_closedDisc (row : Bool) (r : ℝ) : IsClosed (closedDisc row r) :=
  isClosed_le (continuous_incidenceNorm row) continuous_const

theorem interior_closedDisc (row : Bool) {r : ℝ} (hr : 0 < r) :
    interior (closedDisc row r) = (openDisc row r : Set (Incidence row)) := by
  ext x
  rw [interior_eq_compl_closure_compl, mem_compl_iff]
  by_cases hx : x ∈ closedDisc row r
  · rw [closedDisc_closure_compl_iff row hr hx]
    show ¬ _ ↔ incidenceNorm row x < r
    have : incidenceNorm row x ≤ r := hx
    constructor
    · intro h; exact lt_of_le_of_ne this h
    · intro h h'; linarith
  · constructor
    · intro h; exact absurd (subset_closure hx) h
    · intro h; exact absurd (le_of_lt (show incidenceNorm row x < r from h)) hx

theorem frontier_closedDisc (row : Bool) {r : ℝ} (hr : 0 < r) :
    frontier (closedDisc row r) = discBoundary row r := by
  rw [frontier, (isClosed_closedDisc row r).closure_eq, interior_closedDisc row hr]
  ext x
  show incidenceNorm row x ≤ r ∧ ¬ incidenceNorm row x < r ↔ incidenceNorm row x = r
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 (not_lt.1 h2)
  · intro h; exact ⟨h.le, by rw [h]; exact lt_irrefl r⟩

end DiscTopology

section ClosedDiscCharts

open Classical in
/-- The chosen half-space parametrization at a point of the closed disc bundle. -/
def discParamAt (row : Bool) (r : ℝ) (hr : 0 < r) (x : closedDisc row r) :
    letI := (incidenceAtlas row).charts
    HalfParam (F := Fin 3 → ℂ) (closedDisc row r) :=
  if h : incidenceNorm row x.val < r then interiorParam row r x.val
  else collarParam row r hr ⟨x.val, le_antisymm x.property (not_lt.1 h)⟩

theorem discParamAt_mem (row : Bool) (r : ℝ) (hr : 0 < r) (x : closedDisc row r) :
    letI := (incidenceAtlas row).charts
    x.val ∈ (discParamAt row r hr x).W := by
  let := (incidenceAtlas row).charts
  by_cases h : incidenceNorm row x.val < r
  · simp only [discParamAt, dif_pos h]
    exact ⟨mem_chart_source _ _, h⟩
  · simp only [discParamAt, dif_neg h]
    have hx : incidenceNorm row x.val = r := le_antisymm x.property (not_lt.1 h)
    let := (discBoundaryAtlas row r hr).charts
    let iI : ChartedSpace ℝ (Set.Ioo (-(r/2)) (r/2)) :=
      inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (-(r/2)) (r/2),isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    let iP : ChartedSpace (RModel 5 × ℝ) (discBoundary row r × Set.Ioo (-(r/2)) (r/2)) :=
      prodChartedSpace (RModel 5) (discBoundary row r) ℝ (Set.Ioo (-(r/2)) (r/2))
    have hU : x.val ∈ radialAnnulus row (r - r/2) (r + r/2) := by
      show r - r/2 < incidenceNorm row x.val ∧ incidenceNorm row x.val < r + r/2
      rw [hx]; constructor <;> linarith
    let E := radialCollar row r (r/2) hr (half_pos hr) (half_lt_self hr)
    refine ⟨⟨x.val, hU⟩, ?_, rfl⟩
    have h1 := congrArg Prod.fst (E.property.2.1 ⟨x.val, hU⟩)
    have h2 : (E.val.symm ⟨x.val, hU⟩).1 = ⟨x.val, hx⟩ := by
      apply Subtype.ext
      refine h1.trans ?_
      show scaleIncidence row (r / incidenceNorm row x.val) x.val = x.val
      rw [hx, div_self hr.ne', scaleIncidence_one]
    show (E.val.symm ⟨x.val, hU⟩).1 ∈ (chartAt (RModel 5) (⟨x.val, hx⟩ : discBoundary row r)).source
    rw [h2]; exact mem_chart_source _ _

/-- The charts of the closed disc bundle. -/
@[instance_reducible]
def closedDiscCharts (row : Bool) (r : ℝ) (hr : 0 < r) : ChartedSpace (EuclideanHalfSpace 6) (closedDisc row r) :=
  letI := (incidenceAtlas row).charts
  halfCharts (discParamAt row r hr) (discParamAt_mem row r hr)

theorem closedDisc_structure (row : Bool) (r : ℝ) (hr : 0 < r) :
    letI := (incidenceAtlas row).charts
    letI := closedDiscCharts row r hr
    IsManifold (𝓡∂ 6) ∞ (closedDisc row r) ∧
    ContMDiff (𝓡∂ 6) 𝓘(ℝ,Fin 3 → ℂ) ∞ (Subtype.val : closedDisc row r → Incidence row) ∧
    (∀ x : closedDisc row r, Injective (mfderiv (𝓡∂ 6) 𝓘(ℝ,Fin 3 → ℂ) Subtype.val x)) ∧
    (∀ x : closedDisc row r, (chartAt (EuclideanHalfSpace 6) x x).val 0 = 0 ↔ incidenceNorm row x.val = r) ∧
    interior (closedDisc row r) = (openDisc row r : Set (Incidence row)) ∧
    frontier (closedDisc row r) = discBoundary row r ∧
    (∀ x : Incidence row, incidenceNorm row x ^ 2 =
      hermitianNorm (tautologicalIncidenceHomeomorph row x).val.2.1 ^ 2 +
      hermitianNorm (tautologicalIncidenceHomeomorph row x).val.2.2 ^ 2) := by
  let := (incidenceAtlas row).charts
  have := incidence_realManifold row
  let := closedDiscCharts row r hr
  refine ⟨halfCharts_isManifold _ _, halfCharts_val_smooth _ _, halfCharts_val_injective _ _,
    fun x => ?_, interior_closedDisc row hr, frontier_closedDisc row hr, incidenceNorm_sq row⟩
  have e1 : (chartAt (EuclideanHalfSpace 6) x x).val = (discParamAt row r hr x).A x.val :=
    halfParam_chart_apply _ x (discParamAt_mem row r hr x)
  rw [e1, halfParam_boundary_iff _ (discParamAt_mem row r hr x),
    closedDisc_closure_compl_iff row hr x.property]
  exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩

end ClosedDiscCharts

end ComplexGeometry.Conifold
