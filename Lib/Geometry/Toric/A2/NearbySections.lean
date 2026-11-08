/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalSingular
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Lib.Geometry.Toric.A2.LocalSystem
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Model
import Lib.LinearAlgebra.ExteriorPower.RankFourShear
import Lib.Topology.Homotopy.CofinalRetraction

/-!
# Sections of the higher direct images over the punctured disc

The punctured disc `D*_ε` is covered by two sectors, the disc slit along the non-positive reals
(argument `arg t / 2π`) and the disc slit along the non-negative reals (argument
`arg(-t)/2π + 1/2`).  A class `v` of the fibre torus gives a section of `Rᵇq_*ℤ` over each sector
whose germs all evaluate to `v` (`sectorSection`); hence the values of an arbitrary section on a
connected sector are constant (`sectorValue_isLocallyConstant`).  The two arguments agree on the
upper half disc and differ by one turn on the lower half disc, so the value of a section over
`D*_ε` is invariant under the circuit (`puncturedValue_invariant`), and conversely the sector
sections of an invariant class glue (`puncturedSection`).  In the exterior coordinates of the torus
this identifies `Γ(D*_ε, Rᵇq_*ℤ)` with the fixed lattice `(∧ᵇV)^{T₀}`
(`puncturedSectionsCoordinates`), by evaluation at any positive real point
(`puncturedSectionsCoordinates_evaluation`), compatibly with restriction
(`puncturedSections_restrict`), and the nearby stalk `colim_ε Γ(D*_ε, Rᵇq_*ℤ)` with the same lattice
(`nearbyTargetCoordinates`, `nearbyTargetCoordinates_germ`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open TopCat.Sheaf.OpenRestriction
attribute [local instance] HasDerivedCategory.standard

/-- The disc of radius `ε` slit along the non-positive reals. -/
def slitDisc (ε : ℝ) : Opens ℂ :=
  ⟨{t : ℂ | ‖t‖ < ε ∧ t ∈ Complex.slitPlane},
    (isOpen_lt continuous_norm continuous_const).inter Complex.isOpen_slitPlane⟩

/-- The disc of radius `ε` slit along the non-negative reals. -/
def oppositeSlitDisc (ε : ℝ) : Opens ℂ :=
  ⟨{t : ℂ | ‖t‖ < ε ∧ -t ∈ Complex.slitPlane},
    (isOpen_lt continuous_norm continuous_const).inter
      (Complex.isOpen_slitPlane.preimage continuous_neg)⟩

/-- The slit disc as a sector, with argument `arg t / 2π ∈ (-1/2, 1/2)`. -/
def slitSector (ε : ℝ) (hε : ε ≤ 1) : Sector where
  domain := slitDisc ε
  radius t ht := ⟨norm_pos_iff.mpr (Complex.slitPlane_ne_zero ht.2), lt_of_lt_of_le ht.1 hε⟩
  argument := ⟨fun t => Complex.arg t / (2 * Real.pi), by
    refine Continuous.div_const ?_ _
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (Complex.continuousAt_arg t.2.2).comp continuous_subtype_val.continuousAt⟩
  polar t := by
    show (t:ℂ) = (‖(t:ℂ)‖:ℂ) * Complex.exp (2 * Real.pi * ((Complex.arg t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [show (2 * Real.pi * ((Complex.arg t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (Complex.arg t : ℂ) * Complex.I by push_cast; field_simp]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- The opposite slit disc as a sector, with argument `arg (-t) / 2π + 1/2 ∈ (0, 1)`. -/
def oppositeSlitSector (ε : ℝ) (hε : ε ≤ 1) : Sector where
  domain := oppositeSlitDisc ε
  radius t ht := ⟨norm_pos_iff.mpr (fun h => Complex.slitPlane_ne_zero ht.2 (by rw [h, neg_zero])),
    lt_of_lt_of_le ht.1 hε⟩
  argument := ⟨fun t => Complex.arg (-(t:ℂ)) / (2 * Real.pi) + 1 / 2, by
    refine Continuous.add (Continuous.div_const ?_ _) continuous_const
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (Complex.continuousAt_arg t.2.2).comp (f := fun s : oppositeSlitDisc ε => -(s:ℂ))
      (continuous_neg.comp continuous_subtype_val).continuousAt⟩
  polar t := by
    show (t:ℂ) = (‖(t:ℂ)‖:ℂ) * Complex.exp (2 * Real.pi *
      ((Complex.arg (-(t:ℂ)) / (2 * Real.pi) + 1 / 2 : ℝ) : ℂ) * Complex.I)
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [show (2 * Real.pi * ((Complex.arg (-(t:ℂ)) / (2 * Real.pi) + 1 / 2 : ℝ) : ℂ) * Complex.I) =
      (Complex.arg (-(t:ℂ)) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; field_simp,
      Complex.exp_add, Complex.exp_pi_mul_I, ← mul_assoc, ← norm_neg (t:ℂ),
      Complex.norm_mul_exp_arg_mul_I]
    ring


/-! ### Sections over a sector -/

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

/-- The section of `Rⁿq_*ℤ` over a sector represented by the pullback of a class of the torus
along the projection of the trivialization. -/
def sectorSection [ModelHypotheses] (O : Sector) (n : ℕ) (v : Hco F n) :
    (modelDirectImage n).obj.obj (Opposite.op O.domain) :=
  derivedNeighborhoodSection (TopCat.ofHom q)
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
    (allDegreeNormalization (TopCat.ofHom q) _ n) O.domain (sectorClass O n v)

/-- The stalk evaluation of the germ of `sectorSection O n v` is `v` at every point. -/
theorem sectorStalkEvaluation_sectorSection [ModelHypotheses] (O : Sector) (n : ℕ) (v : Hco F n)
    (t : O.domain) :
    (sectorStalkEvaluation O t n).hom
      ((modelDirectImage n).presheaf.germ O.domain t t.2 (sectorSection O n v)) = v := by
  unfold sectorSection
  erw [derivedNeighborhoodSection_germ (TopCat.ofHom q) (t:ℂ) _ n _ O.domain t.2]
  change (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
      (sectorFibreHomeo O t).toHomotopyEquiv n).hom.hom
    ((allDegreeComparison (TopCat.of (Fibre (TopCat.ofHom q) (t:ℂ))) (sectorFibre_lc O t) n).hom.hom
      (stalkToFibre (TopCat.ofHom q) (t:ℂ) Zcoeff
        (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
        (allDegreeNormalization (TopCat.ofHom q) _ n)
        (neighborhoodGerm (TopCat.ofHom q) (t:ℂ) Zcoeff
          (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
          (allDegreeNormalization (TopCat.ofHom q) _ n) O.domain t.2 (sectorClass O n v)))) = v
  rw [allDegreeComparison_eq_comparison]
  rw [comparison_stalkToFibre_germ (TopCat.ofHom q) (t:ℂ) Zcoeff _ n _ O.domain t.2
    (cap_open_locallyContractible _ (sectorCap O).isOpen) (sectorFibre_lc O t)]
  rw [← openIntrinsicEquiv_apply]
  simp only [sectorClass, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
  erw [Iso.inv_hom_id_apply]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← AlgebraicTopology.SingularCochains.pullback_comp,
    ← AlgebraicTopology.SingularCochains.pullback_comp,
    sectorProjection_fibre, AlgebraicTopology.SingularCochains.pullback_id,
    HomologicalComplex.homologyMap_id]
  rfl

/-- The value at a point of a sector of a section of `Rⁿq_*ℤ` over an open containing it. -/
def sectorValue [ModelHypotheses] (O : Sector) (n : ℕ) {U : Opens (TopCat.of ℂ)}
    (s : (modelDirectImage n).obj.obj (Opposite.op U)) (t : O.domain) (ht : (t:ℂ) ∈ U) : Hco F n :=
  (sectorStalkEvaluation O t n).hom ((modelDirectImage n).presheaf.germ U t ht s)

/-- Two sections with the same germs have the same values. -/
theorem sectorStalkEvaluation_injective [ModelHypotheses] (O : Sector) (n : ℕ) (t : O.domain) :
    Function.Injective (sectorStalkEvaluation O t n).hom :=
  (ConcreteCategory.bijective_of_isIso (sectorStalkEvaluation O t n)).1

/-- The values of a section over a sector are locally constant. -/
theorem sectorValue_isLocallyConstant [ModelHypotheses] (O : Sector) (n : ℕ)
    (s : (modelDirectImage n).obj.obj (Opposite.op O.domain)) :
    IsLocallyConstant (fun t : O.domain => sectorValue O n s t t.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  set v := sectorValue O n s t₀ t₀.2
  have hg : (modelDirectImage n).presheaf.germ O.domain t₀ t₀.2 s =
      (modelDirectImage n).presheaf.germ O.domain t₀ t₀.2 (sectorSection O n v) :=
    sectorStalkEvaluation_injective O n t₀ (by rw [sectorStalkEvaluation_sectorSection]; rfl)
  obtain ⟨W, hW, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq (modelDirectImage n).presheaf (t₀:ℂ) t₀.2 t₀.2 s (sectorSection O n v) hg
  have hmem : {t : O.domain | (t:ℂ) ∈ W} ∈ 𝓝 t₀ :=
    (W.isOpen.preimage continuous_subtype_val).mem_nhds hW
  filter_upwards [hmem] with t ht
  show sectorValue O n s t t.2 = v
  unfold sectorValue
  rw [← TopCat.Presheaf.germ_res_apply (modelDirectImage n).presheaf iU (t:ℂ) ht, hres,
    TopCat.Presheaf.germ_res_apply]
  exact sectorStalkEvaluation_sectorSection O n v t


/-- On a connected sector the values of a section are constant. -/
theorem sectorValue_eq [ModelHypotheses] (O : Sector) [PreconnectedSpace O.domain] (n : ℕ)
    (s : (modelDirectImage n).obj.obj (Opposite.op O.domain)) (t t' : O.domain) :
    sectorValue O n s t t.2 = sectorValue O n s t' t'.2 :=
  (sectorValue_isLocallyConstant O n s).apply_eq_of_preconnectedSpace t t'

/-- The value of a restricted section is the value of the section. -/
theorem sectorValue_restrict [ModelHypotheses] (O : Sector) (n : ℕ) {U V : Opens (TopCat.of ℂ)}
    (h : V ≤ U) (s : (modelDirectImage n).obj.obj (Opposite.op U)) (t : O.domain) (ht : (t:ℂ) ∈ V) :
    sectorValue O n ((modelDirectImage n).obj.map (homOfLE h).op s) t ht =
      sectorValue O n s t (h ht) := by
  unfold sectorValue
  rw [TopCat.Presheaf.germ_res_apply]

/-- On a connected sector the values of a section over a larger open are constant. -/
theorem sectorValue_eq_of_le [ModelHypotheses] (O : Sector) [PreconnectedSpace O.domain] (n : ℕ)
    {U : Opens (TopCat.of ℂ)} (hOU : O.domain ≤ U)
    (s : (modelDirectImage n).obj.obj (Opposite.op U)) (t t' : O.domain) :
    sectorValue O n s t (hOU t.2) = sectorValue O n s t' (hOU t'.2) := by
  have h := sectorValue_eq O n ((modelDirectImage n).obj.map (homOfLE hOU).op s) t t'
  unfold sectorValue at h ⊢
  rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h

/-- On the overlap of two sectors whose arguments differ by `k`, the values differ by the
circuit matrix. -/
theorem sectorValue_overlap [ModelHypotheses] (O O' : Sector) (n : ℕ) {U : Opens (TopCat.of ℂ)}
    (s : (modelDirectImage n).obj.obj (Opposite.op U)) (t : ℂ) (htU : t ∈ U)
    (ht : t ∈ O.domain) (ht' : t ∈ O'.domain) (k : ℤ)
    (hk : O'.argument ⟨t,ht'⟩ = O.argument ⟨t,ht⟩ + k) :
    sectorValue O' n s ⟨t, ht'⟩ htU =
      Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n
        (sectorValue O n s ⟨t, ht⟩ htU) :=
  sectorStalkEvaluation_overlap O O' t ht ht' k hk n _

/-- The circuit matrix of zero turns is the identity. -/
theorem circuitMatrix_zero : circuitMatrix 0 = 1 := by
  simp [circuitMatrix]

/-- The circuit matrix of one turn is `M₀⁻¹`. -/
theorem circuitMatrix_one : circuitMatrix 1 = M0inv := by
  simp [circuitMatrix]

theorem Hpull_circuitMatrix_zero (n : ℕ) (a : Hco F n) :
    Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix 0)) n a = a := by
  rw [circuitMatrix_zero, PeriodTorusHigherHomology.torusMatrixMap_one]
  change (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff
    (ContinuousMap.id F)) n).hom a = a
  rw [AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
  rfl


/-! ### The punctured disc -/

def puncturedPlane : Opens (TopCat.of ℂ) := ⟨{z : ℂ | z≠0},isOpen_ne⟩
def discOpen (ε : ℝ) : Opens (TopCat.of ℂ) := ⟨{z : ℂ | ‖z‖<ε},isOpen_lt continuous_norm continuous_const⟩
def puncturedDisc (ε : ℝ) : Opens (TopCat.of ℂ) := discOpen ε ⊓ puncturedPlane

theorem slitDisc_le (ε : ℝ) : slitDisc ε ≤ puncturedDisc ε :=
  fun _ ht => ⟨ht.1, Complex.slitPlane_ne_zero ht.2⟩

theorem oppositeSlitDisc_le (ε : ℝ) : oppositeSlitDisc ε ≤ puncturedDisc ε :=
  fun _ ht => ⟨ht.1, fun h => Complex.slitPlane_ne_zero ht.2 (by rw [show (_ : ℂ) = 0 from h, neg_zero])⟩

theorem puncturedDisc_le (ε : ℝ) : puncturedDisc ε ≤ slitDisc ε ⊔ oppositeSlitDisc ε := by
  intro t ht
  by_cases h : t ∈ Complex.slitPlane
  · exact Or.inl ⟨ht.1, h⟩
  · refine Or.inr ⟨ht.1, ?_⟩
    rw [Complex.mem_slitPlane_iff] at h ⊢
    push Not at h
    obtain ⟨hre, him⟩ := h
    have h0 : t.re ≠ 0 := fun h0 => ht.2 (Complex.ext h0 him)
    left
    rw [Complex.neg_re]
    exact neg_pos.mpr (lt_of_le_of_ne hre h0)

theorem slitDisc_eq (ε : ℝ) : (slitDisc ε : Set ℂ) = Metric.ball (0:ℂ) ε ∩ Complex.slitPlane := by
  ext t
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_inter_iff]
  exact Iff.rfl

theorem oppositeSlitDisc_eq (ε : ℝ) :
    (oppositeSlitDisc ε : Set ℂ) = -(Metric.ball (0:ℂ) ε ∩ Complex.slitPlane) := by
  ext t
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_inter_iff, Set.mem_neg, norm_neg]
  exact Iff.rfl

theorem starConvex_slitDisc (ε : ℝ) (hε : 0 < ε) :
    StarConvex ℝ (((ε/2 : ℝ)) : ℂ) (slitDisc ε : Set ℂ) := by
  rw [slitDisc_eq]
  refine ((convex_ball (0:ℂ) ε).starConvex ?_).inter (Complex.starConvex_ofReal_slitPlane
    (by positivity : (0:ℝ) < ε/2))
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < ε/2)]
  linarith

theorem starConvex_oppositeSlitDisc (ε : ℝ) (hε : 0 < ε) :
    StarConvex ℝ (-(((ε/2 : ℝ)) : ℂ)) (oppositeSlitDisc ε : Set ℂ) := by
  rw [oppositeSlitDisc_eq, ← slitDisc_eq]
  exact (starConvex_slitDisc ε hε).neg

theorem half_mem_slitDisc (ε : ℝ) (hε : 0 < ε) : (((ε/2 : ℝ)) : ℂ) ∈ slitDisc ε := by
  refine ⟨?_, Complex.ofReal_mem_slitPlane.mpr (by positivity)⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < ε/2)]
  linarith

theorem neg_half_mem_oppositeSlitDisc (ε : ℝ) (hε : 0 < ε) :
    -(((ε/2 : ℝ)) : ℂ) ∈ oppositeSlitDisc ε := by
  have h := half_mem_slitDisc ε hε
  exact ⟨by rw [norm_neg]; exact h.1, by rw [neg_neg]; exact h.2⟩

instance slitDisc_preconnected (ε : ℝ) [Fact (0 < ε)] : PreconnectedSpace (slitDisc ε) :=
  @Subtype.preconnectedSpace ℂ _ (slitDisc ε : Set ℂ)
    ((starConvex_slitDisc ε Fact.out).isPathConnected
      (half_mem_slitDisc ε Fact.out)).isConnected.isPreconnected

instance oppositeSlitDisc_preconnected (ε : ℝ) [Fact (0 < ε)] :
    PreconnectedSpace (oppositeSlitDisc ε) :=
  @Subtype.preconnectedSpace ℂ _ (oppositeSlitDisc ε : Set ℂ)
    ((starConvex_oppositeSlitDisc ε Fact.out).isPathConnected
      (neg_half_mem_oppositeSlitDisc ε Fact.out)).isConnected.isPreconnected

/-- A point of the upper half of the punctured disc. -/
def upperPoint (ε : ℝ) : ℂ := (((ε/2 : ℝ)) : ℂ) * Complex.I

theorem upperPoint_im (ε : ℝ) : (upperPoint ε).im = ε/2 := by simp [upperPoint]

theorem norm_upperPoint (ε : ℝ) (hε : 0 < ε) : ‖upperPoint ε‖ = ε/2 := by
  rw [upperPoint, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < ε/2)]

theorem upperPoint_mem_slitDisc (ε : ℝ) (hε : 0 < ε) : upperPoint ε ∈ slitDisc ε :=
  ⟨by rw [norm_upperPoint ε hε]; linarith,
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [upperPoint_im]; positivity))⟩

theorem upperPoint_mem_oppositeSlitDisc (ε : ℝ) (hε : 0 < ε) : upperPoint ε ∈ oppositeSlitDisc ε :=
  ⟨by rw [norm_upperPoint ε hε]; linarith,
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [Complex.neg_im, upperPoint_im]; simp; positivity))⟩

theorem lowerPoint_mem_slitDisc (ε : ℝ) (hε : 0 < ε) : -upperPoint ε ∈ slitDisc ε :=
  ⟨by rw [norm_neg, norm_upperPoint ε hε]; linarith,
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [Complex.neg_im, upperPoint_im]; simp; positivity))⟩

theorem lowerPoint_mem_oppositeSlitDisc (ε : ℝ) (hε : 0 < ε) :
    -upperPoint ε ∈ oppositeSlitDisc ε :=
  ⟨by rw [norm_neg, norm_upperPoint ε hε]; linarith, by
    rw [neg_neg]; exact (upperPoint_mem_slitDisc ε hε).2⟩

/-- On the upper half disc the two arguments agree. -/
theorem oppositeSlitSector_argument_upper (ε : ℝ) (hε : ε ≤ 1) (t : ℂ) (ht : t ∈ slitDisc ε)
    (ht' : t ∈ oppositeSlitDisc ε) (him : 0 < t.im) :
    (oppositeSlitSector ε hε).argument ⟨t, ht'⟩ = (slitSector ε hε).argument ⟨t, ht⟩ + ((0:ℤ):ℝ) := by
  show Complex.arg (-t) / (2 * Real.pi) + 1 / 2 = Complex.arg t / (2 * Real.pi) + ((0:ℤ):ℝ)
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  push_cast
  ring

/-- On the lower half disc the arguments differ by one turn. -/
theorem oppositeSlitSector_argument_lower (ε : ℝ) (hε : ε ≤ 1) (t : ℂ) (ht : t ∈ slitDisc ε)
    (ht' : t ∈ oppositeSlitDisc ε) (him : t.im < 0) :
    (oppositeSlitSector ε hε).argument ⟨t, ht'⟩ = (slitSector ε hε).argument ⟨t, ht⟩ + ((1:ℤ):ℝ) := by
  show Complex.arg (-t) / (2 * Real.pi) + 1 / 2 = Complex.arg t / (2 * Real.pi) + ((1:ℤ):ℝ)
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  push_cast
  ring

/-- The value of a section over the punctured disc at the positive real point `ε/2`. -/
def puncturedValue [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε))) : Hco F n :=
  sectorValue (slitSector ε hε.2.le) n s ⟨_, half_mem_slitDisc ε hε.1⟩
    (slitDisc_le ε (half_mem_slitDisc ε hε.1))

/-- The values of a section over the punctured disc on the slit disc are its value at `ε/2`. -/
theorem sectorValue_slit [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε)))
    (t : ℂ) (ht : t ∈ slitDisc ε) :
    sectorValue (slitSector ε hε.2.le) n s ⟨t, ht⟩ (slitDisc_le ε ht) = puncturedValue n ε hε s := by
  have : Fact (0 < ε) := ⟨hε.1⟩
  have : PreconnectedSpace (slitSector ε hε.2.le).domain := slitDisc_preconnected ε
  exact sectorValue_eq_of_le (slitSector ε hε.2.le) n (slitDisc_le ε) s ⟨t, ht⟩
    ⟨_, half_mem_slitDisc ε hε.1⟩

/-- The values of a section over the punctured disc on the opposite slit disc are its value at
`ε/2`. -/
theorem sectorValue_oppositeSlit [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε)))
    (t : ℂ) (ht : t ∈ oppositeSlitDisc ε) :
    sectorValue (oppositeSlitSector ε hε.2.le) n s ⟨t, ht⟩ (oppositeSlitDisc_le ε ht) =
      puncturedValue n ε hε s := by
  have : Fact (0 < ε) := ⟨hε.1⟩
  have : PreconnectedSpace (oppositeSlitSector ε hε.2.le).domain :=
    oppositeSlitDisc_preconnected ε
  have h := sectorValue_eq_of_le (oppositeSlitSector ε hε.2.le) n (oppositeSlitDisc_le ε) s
    ⟨t, ht⟩ ⟨_, upperPoint_mem_oppositeSlitDisc ε hε.1⟩
  rw [h, sectorValue_overlap (slitSector ε hε.2.le) (oppositeSlitSector ε hε.2.le) n s
    (upperPoint ε) _ (upperPoint_mem_slitDisc ε hε.1) (upperPoint_mem_oppositeSlitDisc ε hε.1) 0
    (oppositeSlitSector_argument_upper ε hε.2.le _ _ _ (by rw [upperPoint_im]; linarith [hε.1])),
    Hpull_circuitMatrix_zero]
  exact sectorValue_slit n ε hε s _ _

/-- The value of a section over the punctured disc is invariant under the circuit. -/
theorem puncturedValue_invariant [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε))) :
    Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n (puncturedValue n ε hε s) =
      puncturedValue n ε hε s := by
  have h := sectorValue_overlap (slitSector ε hε.2.le) (oppositeSlitSector ε hε.2.le) n s
    (-upperPoint ε) (oppositeSlitDisc_le ε (lowerPoint_mem_oppositeSlitDisc ε hε.1))
    (lowerPoint_mem_slitDisc ε hε.1) (lowerPoint_mem_oppositeSlitDisc ε hε.1) 1
    (oppositeSlitSector_argument_lower ε hε.2.le _ _ _ (by
      rw [Complex.neg_im, upperPoint_im]; linarith [hε.1]))
  rw [sectorValue_oppositeSlit, sectorValue_slit, circuitMatrix_one] at h
  exact h.symm

/-- The cover of the punctured disc by the two slit discs. -/
def puncturedCover (ε : ℝ) : Bool → Opens (TopCat.of ℂ)
  | true => slitDisc ε
  | false => oppositeSlitDisc ε

theorem puncturedCover_le (ε : ℝ) (i : Bool) : puncturedCover ε i ≤ puncturedDisc ε := by
  cases i
  · exact oppositeSlitDisc_le ε
  · exact slitDisc_le ε

theorem im_ne_zero_of_mem_both {ε : ℝ} {t : ℂ} (ht : t ∈ slitDisc ε) (ht' : t ∈ oppositeSlitDisc ε) :
    t.im ≠ 0 := by
  intro h
  have h1 := Complex.mem_slitPlane_iff.mp ht.2
  have h2 := Complex.mem_slitPlane_iff.mp ht'.2
  rw [Complex.neg_re, Complex.neg_im] at h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · linarith
    · exact h2 (by rw [h, neg_zero])
  · exact h1 h

/-- On the overlap of the slit discs the two sector sections of an invariant class have the
same germs. -/
theorem sectorSection_germ_overlap [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (V : Hco F n) (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V)
    (x : ℂ) (hx : x ∈ slitDisc ε) (hx' : x ∈ oppositeSlitDisc ε) :
    (modelDirectImage n).presheaf.germ (slitDisc ε) x hx (sectorSection (slitSector ε hε.2.le) n V) =
      (modelDirectImage n).presheaf.germ (oppositeSlitDisc ε) x hx'
        (sectorSection (oppositeSlitSector ε hε.2.le) n V) := by
  apply sectorStalkEvaluation_injective (oppositeSlitSector ε hε.2.le) n ⟨x, hx'⟩
  have h2 := sectorStalkEvaluation_sectorSection (oppositeSlitSector ε hε.2.le) n V ⟨x, hx'⟩
  refine Eq.trans ?_ h2.symm
  have hk : ∃ k : ℤ, (oppositeSlitSector ε hε.2.le).argument ⟨x, hx'⟩ =
      (slitSector ε hε.2.le).argument ⟨x, hx⟩ + k ∧
      Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n V = V := by
    rcases lt_or_gt_of_ne (im_ne_zero_of_mem_both hx hx') with him | him
    · exact ⟨1, oppositeSlitSector_argument_lower ε hε.2.le x hx hx' him, by
        rw [circuitMatrix_one]; exact hV⟩
    · exact ⟨0, oppositeSlitSector_argument_upper ε hε.2.le x hx hx' him,
        Hpull_circuitMatrix_zero n V⟩
  obtain ⟨k, hk, hkV⟩ := hk
  have h := sectorValue_overlap (slitSector ε hε.2.le) (oppositeSlitSector ε hε.2.le) n
    (sectorSection (slitSector ε hε.2.le) n V) x hx hx hx' k hk
  have h1 := sectorStalkEvaluation_sectorSection (slitSector ε hε.2.le) n V ⟨x, hx⟩
  unfold sectorValue at h
  refine h.trans ?_
  refine Eq.trans ?_ hkV
  exact congrArg _ h1

/-- The sector sections of a class over the members of the cover. -/
def coverSections [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1) (V : Hco F n) :
    (i : Bool) → (modelDirectImage n).obj.obj (Opposite.op (puncturedCover ε i))
  | true => sectorSection (slitSector ε hε.2.le) n V
  | false => sectorSection (oppositeSlitSector ε hε.2.le) n V

theorem coverSections_compatible [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (V : Hco F n) (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    TopCat.Presheaf.IsCompatible (modelDirectImage n).obj (puncturedCover ε)
      (coverSections n ε hε V) := by
  intro i j
  cases i <;> cases j
  · rw [show Opens.infLELeft (puncturedCover ε false) (puncturedCover ε false) =
      Opens.infLERight _ _ from Subsingleton.elim _ _]
  · apply TopCat.Presheaf.section_ext (modelDirectImage n)
    intro x hx
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (sectorSection_germ_overlap n ε hε V hV x hx.2 hx.1).symm
  · apply TopCat.Presheaf.section_ext (modelDirectImage n)
    intro x hx
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact sectorSection_germ_overlap n ε hε V hV x hx.1 hx.2
  · rw [show Opens.infLELeft (puncturedCover ε true) (puncturedCover ε true) =
      Opens.infLERight _ _ from Subsingleton.elim _ _]

theorem puncturedDisc_le_iSup (ε : ℝ) : puncturedDisc ε ≤ iSup (puncturedCover ε) := by
  intro t ht
  rcases puncturedDisc_le ε ht with h | h
  · exact Opens.mem_iSup.mpr ⟨true, h⟩
  · exact Opens.mem_iSup.mpr ⟨false, h⟩

/-- The section over the punctured disc glued from the sector sections of an invariant class. -/
def puncturedSection [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1) (V : Hco F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε)) :=
  Classical.choose ((modelDirectImage n).existsUnique_gluing' (puncturedCover ε) (puncturedDisc ε)
    (fun i => homOfLE (puncturedCover_le ε i)) (puncturedDisc_le_iSup ε)
    (coverSections n ε hε V) (coverSections_compatible n ε hε V hV))

theorem puncturedSection_restrict [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (V : Hco F n) (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) (i : Bool) :
    (modelDirectImage n).obj.map (homOfLE (puncturedCover_le ε i)).op (puncturedSection n ε hε V hV) =
      coverSections n ε hε V i :=
  (Classical.choose_spec ((modelDirectImage n).existsUnique_gluing' (puncturedCover ε)
    (puncturedDisc ε) (fun i => homOfLE (puncturedCover_le ε i)) (puncturedDisc_le_iSup ε)
    (coverSections n ε hε V) (coverSections_compatible n ε hε V hV))).1 i

/-- The germ of the glued section at a point of a member of the cover is the germ of the sector
section. -/
theorem puncturedSection_germ [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (V : Hco F n) (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) (i : Bool)
    (x : ℂ) (hx : x ∈ puncturedCover ε i) :
    (modelDirectImage n).presheaf.germ (puncturedDisc ε) x (puncturedCover_le ε i hx)
        (puncturedSection n ε hε V hV) =
      (modelDirectImage n).presheaf.germ (puncturedCover ε i) x hx (coverSections n ε hε V i) := by
  rw [← puncturedSection_restrict n ε hε V hV i, TopCat.Presheaf.germ_res_apply]

theorem puncturedValue_puncturedSection [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (V : Hco F n) (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    puncturedValue n ε hε (puncturedSection n ε hε V hV) = V := by
  unfold puncturedValue sectorValue
  rw [puncturedSection_germ n ε hε V hV true _ (half_mem_slitDisc ε hε.1)]
  exact sectorStalkEvaluation_sectorSection (slitSector ε hε.2.le) n V ⟨_, half_mem_slitDisc ε hε.1⟩

theorem puncturedSection_puncturedValue [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε))) :
    puncturedSection n ε hε (puncturedValue n ε hε s) (puncturedValue_invariant n ε hε s) = s := by
  apply TopCat.Presheaf.section_ext (modelDirectImage n)
  intro x hx
  rcases puncturedDisc_le ε hx with h | h
  · rw [puncturedSection_germ n ε hε _ _ true x h]
    apply sectorStalkEvaluation_injective (slitSector ε hε.2.le) n ⟨x, h⟩
    refine (sectorStalkEvaluation_sectorSection (slitSector ε hε.2.le) n _ ⟨x, h⟩).trans ?_
    exact (sectorValue_slit n ε hε s x h).symm
  · rw [puncturedSection_germ n ε hε _ _ false x h]
    apply sectorStalkEvaluation_injective (oppositeSlitSector ε hε.2.le) n ⟨x, h⟩
    refine (sectorStalkEvaluation_sectorSection (oppositeSlitSector ε hε.2.le) n _ ⟨x, h⟩).trans ?_
    exact (sectorValue_oppositeSlit n ε hε s x h).symm

theorem puncturedValue_add [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s s' : (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε))) :
    puncturedValue n ε hε (s + s') = puncturedValue n ε hε s + puncturedValue n ε hε s' := by
  unfold puncturedValue sectorValue
  rw [map_add, map_add]

theorem puncturedSection_congr [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    {V V' : Hco F n} (h : V = V')
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V)
    (hV' : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V' = V') :
    puncturedSection n ε hε V hV = puncturedSection n ε hε V' hV' := by
  subst h
  rfl

theorem invariant_of_mem (b : Fin 5) (x : Invariants b) :
    Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) b.1 ((torusExteriorCoordinates b).symm x.1) =
      (torusExteriorCoordinates b).symm x.1 := by
  apply (torusExteriorCoordinates b).injective
  rw [torusExteriorCoordinates_monodromy, AddEquiv.apply_symm_apply]
  exact x.2

def puncturedSectionsCoordinates [ModelHypotheses] (b : Fin 5) (ε : ℝ) (hε : 0<ε ∧ ε<1) :
  ((modelDirectImage b.1).obj.obj (Opposite.op (puncturedDisc ε)) : AddCommGrpCat) ≃+ Invariants b where
  toFun s := ⟨torusExteriorCoordinates b (puncturedValue b.1 ε hε s), by
    show monodromy b *ᵥ _ = _
    rw [← torusExteriorCoordinates_monodromy, puncturedValue_invariant]⟩
  invFun x := puncturedSection b.1 ε hε ((torusExteriorCoordinates b).symm x.1) (invariant_of_mem b x)
  left_inv s := by
    refine Eq.trans ?_ (puncturedSection_puncturedValue b.1 ε hε s)
    exact puncturedSection_congr b.1 ε hε (AddEquiv.symm_apply_apply _ _) _ _
  right_inv x := by
    refine Subtype.ext ?_
    show torusExteriorCoordinates b (puncturedValue b.1 ε hε (puncturedSection b.1 ε hε _ _)) = x.1
    rw [puncturedValue_puncturedSection, AddEquiv.apply_symm_apply]
  map_add' s s' := by
    refine Subtype.ext ?_
    show torusExteriorCoordinates b (puncturedValue b.1 ε hε (s + s')) =
      torusExteriorCoordinates b (puncturedValue b.1 ε hε s) +
        torusExteriorCoordinates b (puncturedValue b.1 ε hε s')
    rw [puncturedValue_add, map_add]

theorem puncturedSectionsCoordinates_val [ModelHypotheses] (b : Fin 5) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (s : (modelDirectImage b.1).obj.obj (Opposite.op (puncturedDisc ε))) :
    (puncturedSectionsCoordinates b ε hε s).1 = torusExteriorCoordinates b (puncturedValue b.1 ε hε s) :=
  rfl

/-- A positive real point of the unit slit disc. -/
theorem real_mem_slitDisc {ε r : ℝ} (hr : 0 < r ∧ r < ε) : ((r:ℝ):ℂ) ∈ slitDisc ε :=
  ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2,
    Complex.ofReal_mem_slitPlane.mpr hr.1⟩

theorem sectorMark_congr [ModelHypotheses] {r r' : ℝ} (h : r = r') (hr : 0 < r ∧ r < 1)
    (hr' : 0 < r' ∧ r' < 1) {s s' : ℝ} (hs : s = s') (x : F) :
    sectorMark r hr s x = sectorMark r' hr' s' x := by
  subst h hs
  rfl

def nearbyFibreHomeo [ModelHypotheses] (r : ℝ) (hr : 0<r ∧ r<1) :
  F ≃ₜ Fibre (TopCat.ofHom q) (r:ℂ) :=
  sectorFibreHomeo (slitSector 1 le_rfl) ⟨(r:ℂ), real_mem_slitDisc hr⟩

theorem nearbyFibreHomeo_val [ModelHypotheses] (r : ℝ) (hr : 0<r ∧ r<1) (x : F) :
  (nearbyFibreHomeo r hr x).1 = marking r hr x := by
  refine (sectorFibreHomeo_val _ _ x).trans ?_
  refine sectorMark_congr ?_ _ _ ?_ x
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  · show Complex.arg (r:ℂ) / (2 * Real.pi) = 0
    rw [Complex.arg_ofReal_of_nonneg hr.1.le, zero_div]

theorem nearbyCofinalRetractions [ModelHypotheses] (r : ℝ) (hr : 0<r ∧ r<1) :
  CofinalRetractions (TopCat.ofHom q) (r:ℂ) :=
  sectorCofinalRetractions (slitSector 1 le_rfl) ⟨(r:ℂ), real_mem_slitDisc hr⟩

def nearbyFibreEvaluation [ModelHypotheses] (r : ℝ) (hr : 0<r ∧ r<1) (n : ℕ) :
  TopCat.Presheaf.stalk (modelDirectImage n).obj (r:ℂ) ⟶ Hco F n :=
  canonicalFibreEvaluation (TopCat.ofHom q) (r:ℂ)
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff))
    (nearbyCofinalRetractions r hr) n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff (nearbyFibreHomeo r hr).toHomotopyEquiv n).hom

/-- The nearby fibre evaluation at a positive real point is the stalk evaluation of the slit
disc. -/
theorem nearbyFibreEvaluation_eq [ModelHypotheses] (ε r : ℝ) (hε : ε ≤ 1) (hr : 0 < r ∧ r < ε)
    (n : ℕ) :
    nearbyFibreEvaluation r ⟨hr.1, lt_of_lt_of_le hr.2 hε⟩ n =
      sectorStalkEvaluation (slitSector ε hε) ⟨(r:ℂ), real_mem_slitDisc hr⟩ n := by
  unfold nearbyFibreEvaluation sectorStalkEvaluation
  rw [canonicalFibreEvaluation_closed, Category.assoc]
  have h : (nearbyFibreHomeo r ⟨hr.1, lt_of_lt_of_le hr.2 hε⟩).toHomotopyEquiv.toFun =
      (sectorFibreHomeo (slitSector ε hε) ⟨(r:ℂ), real_mem_slitDisc hr⟩).toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun x => rfl
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom,
    AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom, h]

def puncturedSectionGerm (n : ℕ) (ε : ℝ) (hε : 0<ε) :
  (modelDirectImage n).obj.obj (Opposite.op (puncturedDisc ε)) ⟶ nearbySectionsStalk puncturedPlane (modelDirectImage n) 0 :=
  (nearbyExtensionObjIso puncturedPlane (modelDirectImage n) (discOpen ε)).inv ≫
    TopCat.Presheaf.germ ((nearbyExtension puncturedPlane).obj (modelDirectImage n)).obj
      (discOpen ε) 0 (by simpa [discOpen] using hε)

theorem puncturedSectionsCoordinates_evaluation [ModelHypotheses] (b : Fin 5) (ε r : ℝ)
  (hε : 0<ε ∧ ε<1) (hr : 0<r ∧ r<ε)
  (a : (modelDirectImage b.1).obj.obj (Opposite.op (puncturedDisc ε))) :
  (puncturedSectionsCoordinates b ε hε a).1 = torusExteriorCoordinates b
    ((nearbyFibreEvaluation r ⟨hr.1,lt_trans hr.2 hε.2⟩ b.1).hom
      ((TopCat.Presheaf.germ (modelDirectImage b.1).obj (puncturedDisc ε) (r:ℂ)
        (slitDisc_le ε (real_mem_slitDisc hr))).hom a)) := by
  rw [puncturedSectionsCoordinates_val, ← sectorValue_slit b.1 ε hε a (r:ℂ) (real_mem_slitDisc hr),
    nearbyFibreEvaluation_eq ε r hε.2.le hr]
  rfl

theorem puncturedSections_restrict [ModelHypotheses] (b : Fin 5) (ε δ : ℝ)
  (hε : 0<ε ∧ ε<1) (hδ : 0<δ ∧ δ<1) (hδε : δ≤ε)
  (a : (modelDirectImage b.1).obj.obj (Opposite.op (puncturedDisc ε))) :
  puncturedSectionsCoordinates b δ hδ
    (((modelDirectImage b.1).obj.map (Opposite.op (homOfLE (show puncturedDisc δ ≤ puncturedDisc ε from
      fun _ ht => ⟨lt_of_lt_of_le ht.1 hδε, ht.2⟩)))).hom a) =
  puncturedSectionsCoordinates b ε hε a := by
  have hr : 0 < δ/2 ∧ δ/2 < δ := ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have hr' : 0 < δ/2 ∧ δ/2 < ε := ⟨hr.1, lt_of_lt_of_le hr.2 hδε⟩
  refine Subtype.ext ?_
  refine (puncturedSectionsCoordinates_evaluation b δ (δ/2) hδ hr _).trans ?_
  refine Eq.trans ?_ (puncturedSectionsCoordinates_evaluation b ε (δ/2) hε hr' a).symm
  congr 2
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-! ### The nearby stalk -/

theorem _root_.TopCat.Sheaf.OpenRestriction.cast_refl_inv {X : TopCat.{0}}
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}) {W W' : Opens X} (h : W = W')
    (e : (P.obj (Opposite.op W') ≅ P.obj (Opposite.op W')) =
      (P.obj (Opposite.op W) ≅ P.obj (Opposite.op W'))) :
    (cast e (Iso.refl (P.obj (Opposite.op W')))).inv = P.map (eqToHom h).op := by
  subst h
  simp

/-- The identification `(j_*j^*F)(V) ≅ F(V ∩ U)` is restriction along the equality of opens. -/
theorem _root_.TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_inv {X : TopCat.{0}}
    (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X) (V : Opens X) :
    (nearbyExtensionObjIso U F V).inv =
      F.obj.map (eqToHom (TopologicalSpace.Opens.functor_map_eq_inf U V)).op := by
  unfold nearbyExtensionObjIso
  exact TopCat.Sheaf.OpenRestriction.cast_refl_inv F.obj _ _

/-- Coordinates of restrictions to punctured discs of a section over a common open agree. -/
theorem puncturedSectionsCoordinates_restrict_eq [ModelHypotheses] (b : Fin 5)
    {W : Opens (TopCat.of ℂ)} (ε ε' : ℝ) (hε : 0<ε ∧ ε<1) (hε' : 0<ε' ∧ ε'<1)
    (f : puncturedDisc ε ⟶ W) (f' : puncturedDisc ε' ⟶ W)
    (x : (modelDirectImage b.1).obj.obj (Opposite.op W)) :
    puncturedSectionsCoordinates b ε hε ((modelDirectImage b.1).obj.map f.op x) =
      puncturedSectionsCoordinates b ε' hε' ((modelDirectImage b.1).obj.map f'.op x) := by
  set m := min ε ε'
  have hm : 0 < m ∧ m < 1 := ⟨lt_min hε.1 hε'.1, lt_of_le_of_lt (min_le_left _ _) hε.2⟩
  rw [← puncturedSections_restrict b ε m hε hm (min_le_left _ _),
    ← puncturedSections_restrict b ε' m hε' hm (min_le_right _ _)]
  congr 1
  have e : ∀ (g : puncturedDisc m ⟶ puncturedDisc ε) (g' : puncturedDisc m ⟶ puncturedDisc ε'),
      (modelDirectImage b.1).obj.map f.op ≫ (modelDirectImage b.1).obj.map g.op =
        (modelDirectImage b.1).obj.map f'.op ≫ (modelDirectImage b.1).obj.map g'.op := by
    intro g g'
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom (e _ _) x

/-- Coordinates of restrictions to punctured discs agree through a further restriction. -/
theorem puncturedSectionsCoordinates_restrict_eq₂ [ModelHypotheses] (b : Fin 5)
    {W W' : Opens (TopCat.of ℂ)} (g : W' ⟶ W) (ε ε' : ℝ) (hε : 0<ε ∧ ε<1) (hε' : 0<ε' ∧ ε'<1)
    (f : puncturedDisc ε ⟶ W') (f' : puncturedDisc ε' ⟶ W)
    (x : (modelDirectImage b.1).obj.obj (Opposite.op W)) :
    puncturedSectionsCoordinates b ε hε
        ((modelDirectImage b.1).obj.map f.op ((modelDirectImage b.1).obj.map g.op x)) =
      puncturedSectionsCoordinates b ε' hε' ((modelDirectImage b.1).obj.map f'.op x) := by
  have e : (modelDirectImage b.1).obj.map g.op ≫ (modelDirectImage b.1).obj.map f.op =
      (modelDirectImage b.1).obj.map (f ≫ g).op := by
    rw [← Functor.map_comp]
    rfl
  rw [← ConcreteCategory.comp_apply, e]
  exact puncturedSectionsCoordinates_restrict_eq b ε ε' hε hε' (f ≫ g) f' x

theorem exists_disc_le (U : Opens (TopCat.of ℂ)) (h0 : (0:ℂ) ∈ U) :
    ∃ ε : ℝ, (0<ε ∧ ε<1) ∧ discOpen ε ≤ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp U.isOpen 0 h0
  refine ⟨min δ (1/2), ⟨lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le ht (min_le_left _ _)

/-- A radius of a disc about the origin inside a neighbourhood of the origin. -/
def nbhdRadius (U : Opens (TopCat.of ℂ)) (h0 : (0:ℂ) ∈ U) : ℝ := Classical.choose (exists_disc_le U h0)

theorem nbhdRadius_spec (U : Opens (TopCat.of ℂ)) (h0 : (0:ℂ) ∈ U) :
    (0 < nbhdRadius U h0 ∧ nbhdRadius U h0 < 1) ∧ discOpen (nbhdRadius U h0) ≤ U :=
  Classical.choose_spec (exists_disc_le U h0)

/-- The trace on the punctured plane of an open of the plane, as an open of the plane. -/
abbrev nearbyOpen (U : Opens (TopCat.of ℂ)) : Opens (TopCat.of ℂ) :=
  (openImage puncturedPlane).obj (preimageOpen puncturedPlane U)

theorem puncturedDisc_le_nearbyOpen {ε : ℝ} {U : Opens (TopCat.of ℂ)} (h : discOpen ε ≤ U) :
    puncturedDisc ε ≤ nearbyOpen U :=
  fun t ht => ⟨⟨t, ht.2⟩, h ht.1, rfl⟩

/-- The coordinates of the sections of `j_*j^*Rᵇq_*ℤ` near the origin, through the punctured disc
of a chosen radius. -/
def nearbyEvaluation [ModelHypotheses] (b : Fin 5) :
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation
      ((nearbyExtension puncturedPlane).obj (modelDirectImage b.1)).obj 0
      (AddCommGrpCat.of (Invariants b)) where
  app U := AddCommGrpCat.ofHom
    ((puncturedSectionsCoordinates b (nbhdRadius U.1 U.2) (nbhdRadius_spec U.1 U.2).1).toAddMonoidHom.comp
      ((modelDirectImage b.1).obj.map
        (homOfLE (puncturedDisc_le_nearbyOpen (nbhdRadius_spec U.1 U.2).2)).op).hom)
  naturality {U V} i := by
    refine AddCommGrpCat.ext fun x => ?_
    exact puncturedSectionsCoordinates_restrict_eq₂ b _ _ _ _ _ _ _ x

theorem nearbyOpen_discOpen_le (ε : ℝ) : nearbyOpen (discOpen ε) ≤ puncturedDisc ε := by
  rintro t ⟨y, hy, rfl⟩
  exact ⟨hy, y.2⟩

theorem nearbyEvaluation_bijective [ModelHypotheses] (b : Fin 5) (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (h0 : (0:ℂ) ∈ discOpen ε) :
    Function.Bijective ((nearbyEvaluation b).app ⟨discOpen ε, h0⟩) := by
  let ι : puncturedDisc ε ⟶ nearbyOpen (discOpen ε) := homOfLE (puncturedDisc_le_nearbyOpen le_rfl)
  have : IsIso ι := ⟨⟨homOfLE (nearbyOpen_discOpen_le ε), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hfun : ⇑((nearbyEvaluation b).app ⟨discOpen ε, h0⟩) =
      (puncturedSectionsCoordinates b ε hε) ∘ ((modelDirectImage b.1).obj.map ι.op) := by
    funext x
    exact puncturedSectionsCoordinates_restrict_eq b _ _ _ _ _ _ x
  rw [hfun]
  exact (puncturedSectionsCoordinates b ε hε).bijective.comp
    (ConcreteCategory.bijective_of_isIso ((modelDirectImage b.1).obj.map ι.op))

def nearbyTargetCoordinates [ModelHypotheses] (b : Fin 5) :
  (nearbySectionsStalk puncturedPlane (modelDirectImage b.1) 0 : AddCommGrpCat) ≃+ Invariants b :=
  AddEquiv.ofBijective
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap _ 0 _ (nearbyEvaluation b)).hom
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_bijective_of_cofinal _ 0 _
      (nearbyEvaluation b) fun U h0 =>
        ⟨discOpen (nbhdRadius U h0), (nbhdRadius_spec U h0).2,
          by simpa [discOpen] using (nbhdRadius_spec U h0).1.1,
          nearbyEvaluation_bijective b _ (nbhdRadius_spec U h0).1 _⟩)

theorem nearbyTargetCoordinates_germ [ModelHypotheses] (b : Fin 5) (ε : ℝ) (hε : 0<ε ∧ ε<1)
  (a : (modelDirectImage b.1).obj.obj (Opposite.op (puncturedDisc ε))) :
  nearbyTargetCoordinates b ((puncturedSectionGerm b.1 ε hε.1).hom a) = puncturedSectionsCoordinates b ε hε a := by
  change (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap _ 0 _ (nearbyEvaluation b))
    (TopCat.Presheaf.germ ((nearbyExtension puncturedPlane).obj (modelDirectImage b.1)).obj
      (discOpen ε) 0 _ ((nearbyExtensionObjIso puncturedPlane (modelDirectImage b.1) (discOpen ε)).inv a)) = _
  rw [TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ,
    TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_inv]
  refine (puncturedSectionsCoordinates_restrict_eq₂ b _ _ ε _ hε _ (𝟙 (puncturedDisc ε)) a).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

end Geometry.Toric.A2














