/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Filling
import Lib.Geometry.Complex.Cusp.ExponentialQuotient

/-!
# Exact exponential uniformization of the punctured filled quotient

For a filling of radius `ρ` and a scaled correction `aC`, the full periods `Q(ζ) = ζB + aC(q)` form
cusp period data with monodromy `-B` (`restrictedPeriods`). Exponentiation
`[ζ, v] ↦ [(e^{2πiv}, e^{2πiζ})]` is a biholomorphism from the logarithmic period quotient onto
the punctured part of the filled quotient (`puncturedOpen`), with height `e^{2πiζ}`
(`punctured_uniformization`).
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling
universe u

/-- The cusp period data of the scaled correction on the filling radius. -/
def restrictedPeriods {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (F : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) : CuspPeriodData g where
  radius := ρ
  positive := F.positive
  less_one := lt_of_le_of_lt hρ C.less_one
  monodromy := -P.block
  unimodular := by
    rw [Matrix.det_neg]
    exact ((isUnit_neg_one (α := ℤ)).pow _).mul P.unimodular
  correction q := (a:ℂ) • C.value q
  holomorphic := by
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      analyticOnNhd_const.mul ((C.holomorphic i j).mono (Metric.ball_subset_ball hρ))
  nondegenerate := by
    intro s hs
    have h := F.nondegenerate a ha s hs
    have he : (-s • (-P.block).map (Int.cast : ℤ → ℂ) +
        (a:ℂ) • C.value (Complex.exp (2*Real.pi*Complex.I*s))) = periodMatrix P.block C a s := by
      rw [periodMatrix, Matrix.map_neg _ (fun a => Int.cast_neg a), smul_neg, neg_smul, neg_neg]
    rw [he]
    exact h

private theorem continuous_filledHeight {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) :
    Continuous (filledHeight P C ρ hρ) := by
  let _ := correctedAction P C ρ hρ
  let _ := (toricFanAtlas P.fan).charts
  exact continuous_quot_lift _ (Continuous.subtype_mk
    ((toricHeight_holomorphic P.fan P.heightOne).continuous.comp continuous_subtype_val) _)

/-- The punctured part of a filled quotient. -/
def puncturedOpen {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) : TopologicalSpace.Opens (Filled P C ρ hρ) :=
  ⟨{x | (filledHeight P C ρ hρ x).val ≠ 0},
    isOpen_ne_fun (continuous_subtype_val.comp (continuous_filledHeight P C ρ hρ)) continuous_const⟩

section Dense
variable {g : ℕ} {ι : Type u}

private theorem exists_maximal (P : PeriodicFan g ι) : ∃ j, IsMaximalCone P j := by
  have h : (0 : Fin g → ℝ) ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp h
  obtain ⟨j, hj, -, -⟩ := exists_maximalChartPoint P (toricChartMap P.fan i 1)
  exact ⟨j, hj⟩

/-- The maximal chart coordinates of the dense-torus point with coordinates `t`. -/
private def denseCoords (P : PeriodicFan g ι) (j : ι) (t : (Fin g → ℂ) × ℂ) : Fin (g+1) → ℂ :=
  fun k => (∏ l : Fin g, t.1 l ^ ((P.fan.cone j).characterCoordinate k).val l.castSucc) *
    t.2 ^ ((P.fan.cone j).characterCoordinate k).val (Fin.last g)

private theorem denseCoords_ne (P : PeriodicFan g ι) (j : ι) {ρ : ℝ} (t : ToricOpen g ρ) (k : Fin (g+1)) :
    denseCoords P j t.val k ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (t.property.1 l))
    (zpow_ne_zero _ (norm_pos_iff.mp t.property.2.1))

private theorem dense_eq (P : PeriodicFan g ι) {j : ι} (hj : IsMaximalCone P j) {ρ : ℝ}
    (t : ToricOpen g ρ) :
    (denseTorusPoint P ρ t).val = toricChartMap P.fan j (maximalChartPoint P hj (denseCoords P j t.val)) := by
  have hu := t.property.1
  have hq := norm_pos_iff.mp t.property.2.1
  rw [← denseTorusPoint_of_characters P ρ t j (torusCharacter P.fan j t.val.1 t.val.2 hu hq)
    (torusCharacter_apply P.fan j t.val.1 t.val.2 hu hq)]
  congr 1
  rw [← maximalChartPoint_coordinates P hj (torusCharacter P.fan j t.val.1 t.val.2 hu hq)]
  rfl

/-- The height of the dense-torus point with coordinates `(u, q)` is `q`. -/
theorem toricHeight_dense (P : PeriodicFan g ι) {ρ : ℝ} (t : ToricOpen g ρ) :
    toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val = t.val.2 := by
  obtain ⟨j, hj⟩ := exists_maximal P
  rw [dense_eq P hj, toricHeight_maximalChartPoint]
  have hq := norm_pos_iff.mp t.property.2.1
  have key : (heightCharacter g) = ∑ k, dotProduct (heightCharacter g) ((P.fan.cone j).basis k) •
      ((P.fan.cone j).characterCoordinate k).val := (SmoothCone.character_decomposition _ _).symm
  have hdot (k : Fin (g+1)) : dotProduct (heightCharacter g) ((P.fan.cone j).basis k) = 1 := by
    simp [heightCharacter, dotProduct, Pi.single_apply, maximal_basis_last P hj k]
  simp only [hdot, one_smul] at key
  have hu := t.property.1
  have hmem := heightCharacter_mem P.fan P.heightOne j
  have := torusCharacter_apply P.fan j t.val.1 t.val.2 hu hq ⟨heightCharacter g, hmem⟩
  simp [heightCharacter, Fin.castSucc_ne_last] at this
  rw [← this]
  have h2 : ∏ k, denseCoords P j t.val k =
      torusCharacter P.fan j t.val.1 t.val.2 hu hq (∏ k, Multiplicative.ofAdd
        ((P.fan.cone j).characterCoordinate k)) := by
    rw [map_prod]
    rfl
  rw [h2]
  congr 1
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [toAdd_prod]
  simp only [toAdd_ofAdd, AddSubmonoid.coe_finsetSum]
  exact key.symm

end Dense

section DenseHolomorphic
variable {g : ℕ} {ι : Type u}

private theorem maximalChartPoint_holomorphic (P : PeriodicFan g ι) {j : ι} (hj : IsMaximalCone P j) :
    Hol (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (Fin (g+1) → ℂ)) (P.fan.cone j).atlas.charts
      (maximalChartPoint P hj) := by
  let σ := P.fan.cone j
  let _ := σ.atlas.charts
  have h1 : ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun z : Fin (g+1) → ℂ => (⟨z, mem_smoothChartOpen_of_maximal P hj z⟩ : σ.smoothChartOpen)) :=
    (ComplexManifold.holomorphic_into_open_iff σ.smoothChartOpen _).mpr contMDiff_id
  exact σ.coordinateHomeomorph_biholomorphic.2.comp h1

/-- The dense-torus point is holomorphic in its torus coordinates. -/
private theorem dense_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    ContMDiff 𝓘(ℂ, (Fin g → ℂ) × ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 (denseTorusPoint P ρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ := (toricFanAtlas P.fan).charts
  have := (toricFanAtlas P.fan).manifold
  obtain ⟨j, hj⟩ := exists_maximal P
  let _ := (P.fan.cone j).atlas.charts
  have hc : ContMDiff 𝓘(ℂ, (Fin g → ℂ) × ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun t : ToricOpen g ρ => denseCoords P j t.val) := by
    refine (ComplexManifold.holomorphic_on_open_iff (toricOpenSet g ρ) _).mp ?_
    refine ContDiffOn.contMDiffOn ?_
    intro t ht
    refine ContDiffAt.contDiffWithinAt ?_
    refine contDiffAt_pi.mpr fun k => ?_
    have hA : AnalyticAt ℂ (fun t : (Fin g → ℂ) × ℂ => denseCoords P j t k) t := by
      refine AnalyticAt.mul ?_ ?_
      · refine Finset.analyticAt_fun_prod _ fun l _ => ?_
        exact (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ _ ℂ)).analyticAt t).zpow
          (ht.1 l)
      · exact ((ContinuousLinearMap.snd ℂ (Fin g → ℂ) ℂ).analyticAt t).zpow
          (norm_pos_iff.mp ht.2.1)
    exact hA.contDiffAt
  have hm := (toricChartMap_open P.fan j).2.comp ((maximalChartPoint_holomorphic P hj).comp hc)
  refine (ComplexManifold.holomorphic_into_open_iff (toricTubeOpen P.fan P.heightOne ρ) _).mpr ?_
  refine hm.congr fun t => ?_
  exact dense_eq P hj t

private theorem continuous_tubeHeightC (P : PeriodicFan g ι) (ρ : ℝ) :
    Continuous (fun x : ToricTube P.fan P.heightOne ρ => toricHeight P.fan P.heightOne x.val) := by
  let _ := (toricFanAtlas P.fan).charts
  exact (toricHeight_holomorphic P.fan P.heightOne).continuous.comp continuous_subtype_val

/-- The positive-height part of the tube. -/
private def torusPart (P : PeriodicFan g ι) (ρ : ℝ) :
    TopologicalSpace.Opens (ToricTube P.fan P.heightOne ρ) :=
  ⟨(fun x : ToricTube P.fan P.heightOne ρ => toricHeight P.fan P.heightOne x.val) ⁻¹' {0}ᶜ,
    (continuous_tubeHeightC P ρ).isOpen_preimage _ isOpen_compl_singleton⟩

/-- Every positive-height point of the tube is a dense-torus point. -/
theorem exists_dense (P : PeriodicFan g ι) {ρ : ℝ} (x : ToricTube P.fan P.heightOne ρ)
    (hx : toricHeight P.fan P.heightOne x.val ≠ 0) : ∃ t : ToricOpen g ρ, denseTorusPoint P ρ t = x := by
  obtain ⟨i, hi, z, hz⟩ := exists_maximalChartPoint P x.val
  have hheight : toricHeight P.fan P.heightOne x.val = ∏ k, z k := by
    rw [← hz]; exact toricHeight_maximalChartPoint P hi z
  have hq0 : ∏ k, z k ≠ 0 := by rw [← hheight]; exact hx
  have hz' : ∀ k, z k ≠ 0 := fun k => (Finset.prod_ne_zero_iff.mp hq0) k (Finset.mem_univ k)
  have hqρ : ‖∏ k, z k‖ < ρ := by rw [← hheight]; exact x.property
  let pt : ToricOpen g ρ := ⟨maximalTorusCoordinates P i z, fun l => by
    simp only [maximalTorusCoordinates]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz' k),
    norm_pos_iff.mpr hq0, hqρ⟩
  have h := denseTorusPoint_of_characters P ρ pt i _ (maximalChartPoint_characters P hi hz')
  refine ⟨pt, Subtype.ext ?_⟩
  rw [← h, hz]

/-- The dense-torus point determines its torus coordinates. -/
theorem dense_injective (P : PeriodicFan g ι) (ρ : ℝ) :
    Function.Injective (denseTorusPoint P ρ) := by
  intro t t' h
  obtain ⟨j, hj⟩ := exists_maximal P
  have h1 := dense_eq P hj t
  have h2 := dense_eq P hj t'
  rw [h, h2] at h1
  have hp := toricChartMap_injective P.fan j h1
  have hc := congrArg (fun p => ((P.fan.cone j).coordinateHomeomorph p).val) hp
  simp only [coordinates_maximalChartPoint] at hc
  have hu := t.property.1
  have hq := norm_pos_iff.mp t.property.2.1
  have hu' := t'.property.1
  have hq' := norm_pos_iff.mp t'.property.2.1
  have e1 : maximalChartPoint P hj (denseCoords P j t.val) = torusCharacter P.fan j t.val.1 t.val.2 hu hq := by
    rw [← maximalChartPoint_coordinates P hj (torusCharacter P.fan j t.val.1 t.val.2 hu hq)]; rfl
  have e2 : maximalChartPoint P hj (denseCoords P j t'.val) =
      torusCharacter P.fan j t'.val.1 t'.val.2 hu' hq' := by
    rw [← maximalChartPoint_coordinates P hj (torusCharacter P.fan j t'.val.1 t'.val.2 hu' hq')]; rfl
  have huq := torusCharacters_unique P hj (maximalChartPoint P hj (denseCoords P j t.val)) hq
    (fun m => by rw [e1]; exact torusCharacter_apply P.fan j _ _ hu hq m)
    (fun m => by rw [← hc, e2]; exact torusCharacter_apply P.fan j _ _ hu' hq' m)
  exact Subtype.ext (Prod.ext huq.1 huq.2)

/-- The torus coordinates of a positive-height point. -/
private def denseInverse (P : PeriodicFan g ι) (ρ : ℝ) (x : torusPart P ρ) : ToricOpen g ρ :=
  Classical.choose (exists_dense P x.val x.property)

private theorem dense_denseInverse (P : PeriodicFan g ι) (ρ : ℝ) (x : torusPart P ρ) :
    denseTorusPoint P ρ (denseInverse P ρ x) = x.val :=
  Classical.choose_spec (exists_dense P x.val x.property)

private theorem denseInverse_formula (P : PeriodicFan g ι) {j : ι} (hj : IsMaximalCone P j) (ρ : ℝ)
    (x : torusPart P ρ) :
    (denseInverse P ρ x).val =
      maximalTorusCoordinates P j (toricChartPartialHomeomorph P.fan j x.val.val) ∧
    ∀ k, toricChartPartialHomeomorph P.fan j x.val.val k ≠ 0 := by
  set t := denseInverse P ρ x
  have h1 := dense_eq P hj t
  rw [dense_denseInverse] at h1
  obtain ⟨-, -, hθv, -, -⟩ := toricChartPartialHomeomorph_spec P.fan j
  have hθ : toricChartPartialHomeomorph P.fan j x.val.val = denseCoords P j t.val := by
    rw [h1, hθv, coordinates_maximalChartPoint]
  rw [hθ]
  refine ⟨?_, denseCoords_ne P j t⟩
  have hu := t.property.1
  have hq := norm_pos_iff.mp t.property.2.1
  have e1 : maximalChartPoint P hj (denseCoords P j t.val) = torusCharacter P.fan j t.val.1 t.val.2 hu hq := by
    rw [← maximalChartPoint_coordinates P hj (torusCharacter P.fan j t.val.1 t.val.2 hu hq)]; rfl
  have huq := torusCharacters_unique P hj (maximalChartPoint P hj (denseCoords P j t.val)) hq
    (fun m => by rw [e1]; exact torusCharacter_apply P.fan j _ _ hu hq m)
    (maximalChartPoint_characters P hj (denseCoords_ne P j t))
  exact Prod.ext huq.1 huq.2

private theorem denseInverse_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, (Fin g → ℂ) × ℂ) 1 (denseInverse P ρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := (toricFanAtlas P.fan).charts
  have := (toricFanAtlas P.fan).manifold
  obtain ⟨j, hj⟩ := exists_maximal P
  obtain ⟨hθs, -, hθv, hθh, -⟩ := toricChartPartialHomeomorph_spec P.fan j
  set θ := toricChartPartialHomeomorph P.fan j
  refine (ComplexManifold.holomorphic_into_open_iff (toricOpenSet g ρ) _).mpr ?_
  intro x
  have hx := denseInverse_formula P hj ρ x
  -- the point lies in the chart
  have hsrc : x.val.val ∈ θ.source := by
    rw [hθs, ← dense_denseInverse P ρ x, dense_eq P hj]; exact Set.mem_range_self _
  have hvalc : ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun x : torusPart P ρ => x.val.val) :=
    (toricTube_inclusion_localBiholomorphic P.fan P.heightOne ρ).contMDiff.comp
      (contMDiff_subtype_val (U := torusPart P ρ))
  have hθc : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun x : torusPart P ρ => θ x.val.val) x :=
    ContMDiffAt.comp (x := x) (f := fun x : torusPart P ρ => x.val.val) (g := θ)
      ((show ContMDiffOn 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 θ θ.source from hθh).contMDiffAt
        (θ.open_source.mem_nhds hsrc)) (hvalc x)
  have hT : ContMDiffAt 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, (Fin g → ℂ) × ℂ) 1
      (fun x : torusPart P ρ => maximalTorusCoordinates P j (θ x.val.val)) x := by
    have hA : AnalyticAt ℂ (maximalTorusCoordinates P j) (θ x.val.val) := by
      refine AnalyticAt.prod ?_ ?_
      · refine analyticAt_pi_iff.mpr fun l => ?_
        refine Finset.analyticAt_fun_prod _ fun k _ => ?_
        exact ((ContinuousLinearMap.proj k : (Fin (g+1) → ℂ) →L[ℂ] ℂ).analyticAt _).zpow (hx.2 k)
      · exact Finset.analyticAt_fun_prod _ fun k _ =>
          (ContinuousLinearMap.proj k : (Fin (g+1) → ℂ) →L[ℂ] ℂ).analyticAt _
    exact ContMDiffAt.comp (x := x) (f := fun x : torusPart P ρ => θ x.val.val)
      (g := maximalTorusCoordinates P j) hA.contDiffAt.contMDiffAt hθc
  refine hT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact (denseInverse_formula P hj ρ y).1

/-- Dense torus coordinates are local holomorphic coordinates on the positive-height tube. -/
theorem denseTorusPoint_localBiholomorphic {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (ρ : ℝ) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    IsLocalDiffeomorph 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (denseTorusPoint P ρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let f : ToricOpen g ρ → torusPart P ρ := fun t =>
    ⟨denseTorusPoint P ρ t, by
      change toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val ≠ 0
      rw [toricHeight_dense]
      exact norm_pos_iff.mp t.property.2.1⟩
  have hf : ContMDiff 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 f :=
    (ComplexManifold.holomorphic_into_open_iff (torusPart P ρ) f).mpr (dense_holomorphic P ρ)
  let e : ToricOpen g ρ ≃ₜ torusPart P ρ :=
    { toFun := f
      invFun := denseInverse P ρ
      left_inv t := dense_injective P ρ (dense_denseInverse P ρ (f t))
      right_inv t := Subtype.ext (dense_denseInverse P ρ t)
      continuous_toFun := hf.continuous
      continuous_invFun := (denseInverse_holomorphic P ρ).continuous }
  intro t
  let _ : Nonempty (ToricOpen g ρ) := ⟨t⟩
  let ep := e.toOpenPartialHomeomorph
  let ed : PartialDiffeomorph 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ)
      (ToricOpen g ρ) (torusPart P ρ) 1 :=
    { toPartialEquiv := ep.toPartialEquiv
      open_source := ep.open_source
      open_target := ep.open_target
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := (denseInverse_holomorphic P ρ).contMDiffOn }
  have he : IsLocalDiffeomorphAt 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 e t :=
    ⟨ed, by trivial, fun _ _ => rfl⟩
  exact he.comp 𝓘(ℂ,Fin (g+1) → ℂ) (ToricTube P.fan P.heightOne ρ)
    (ComplexManifold.open_inclusion (torusPart P ρ) (e t))

end DenseHolomorphic

section Uniformization
variable {g : ℕ} {ι : Type u}

/-- The cusp action of the restricted periods is the corrected action with opposite label. -/
private theorem cusp_smul_eq (P : PeriodicFan g ι) (C : Correction g) {ρ : ℝ} {hρ : ρ ≤ C.radius}
    {ε : ℝ} (F : FillingData P C ρ hρ ε) {a : ℝ} (ha : a ∈ Set.Icc (-ε) (1+ε))
    (ℓ : Multiplicative (Fin g → ℤ)) (t : ToricOpen g (restrictedPeriods P C ρ hρ ε F a ha).radius) :
    letI := cuspToricAction (restrictedPeriods P C ρ hρ ε F a ha)
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    denseTorusPoint P ρ (ℓ • t) = (ℓ⁻¹) • denseTorusPoint P ρ t := by
  let _ := cuspToricAction (restrictedPeriods P C ρ hρ ε F a ha)
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  have := correctedAction_dense_formula P (scaledCorrection C a) ρ hρ (Multiplicative.toAdd ℓ⁻¹) t
  rw [show (Multiplicative.ofAdd (Multiplicative.toAdd ℓ⁻¹) : Multiplicative (Fin g → ℤ)) = ℓ⁻¹ from rfl]
    at this
  rw [this]
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · funext j
    change t.val.1 j * t.val.2 ^ ((-P.block).mulVec (Multiplicative.toAdd ℓ) j) *
        cuspUnit (restrictedPeriods P C ρ hρ ε F a ha) (Multiplicative.toAdd ℓ) t.val.2 j = _
    simp only [cuspUnit, restrictedPeriods, toAdd_inv, Matrix.neg_mulVec, Matrix.mulVec_neg,
      scaledCorrection]
    congr 2
    have he : (fun i => ((-Multiplicative.toAdd ℓ) i : ℂ)) = -(fun i => ((Multiplicative.toAdd ℓ) i : ℂ)) := by
      funext i; simp
    rw [he, Matrix.mulVec_neg]
    simp only [Pi.neg_apply, mul_neg, neg_mul]
  · rfl

end Uniformization

/-- Exponentiation is a biholomorphism of the logarithmic period quotient onto the punctured
filled quotient, with height `e^{2πiζ}`. -/
theorem punctured_uniformization {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (F : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    let D := restrictedPeriods P C ρ hρ ε F a ha
    letI := (F.atlas a ha).charts
    ∃ e : CuspLogQuotient D ≃ₜ puncturedOpen P (scaledCorrection C a) ρ hρ,
      Bihol (cuspLogAtlas D).charts
        (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (puncturedOpen P (scaledCorrection C a) ρ hρ)) e ∧
      ∀ p : LogStrip (cuspHeight D) × (Fin g → ℂ),
        (e (cuspLogMk D p)).val=
          filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ (cuspExpPoint D p)) ∧
        (filledHeight P (scaledCorrection C a) ρ hρ (e (cuspLogMk D p)).val).val=
          Complex.exp (2*Real.pi*Complex.I*p.1.val) := by
  intro D
  let _ := (F.atlas a ha).charts
  have hFm := (F.atlas a ha).manifold
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have hTm := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  let _ := cuspToricAction D
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  have hcov := cuspToricMk_covering D
  have hcsmul : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricOpen g D.radius) :=
    hcov.toContinuousConstSMul
  have hTsmul : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) :=
    ⟨fun γ => (correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hρ) (Multiplicative.toAdd γ)).continuous⟩
  have hne : ∀ t : ToricOpen g ρ,
      (filledHeight P (scaledCorrection C a) ρ hρ
        (filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ t))).val ≠ 0 := by
    intro t
    show toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val ≠ 0
    rw [toricHeight_dense]; exact norm_pos_iff.mp t.property.2.1
  let pmap : ToricOpen g D.radius → puncturedOpen P (scaledCorrection C a) ρ hρ := fun t =>
    ⟨filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ t), hne t⟩
  have hdc : Continuous (denseTorusPoint P ρ) := (dense_holomorphic P ρ).continuous
  have hcont : Continuous pmap := (continuous_quot_mk.comp hdc).subtype_mk _
  have himage : ∀ U : Set (ToricOpen g D.radius), denseTorusPoint P ρ '' U =
      Subtype.val '' (denseInverse P ρ ⁻¹' U) := by
    intro U
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      let x : torusPart P ρ := ⟨denseTorusPoint P ρ t, by
        show toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val ≠ 0
        rw [toricHeight_dense]; exact norm_pos_iff.mp t.property.2.1⟩
      have : denseInverse P ρ x = t := dense_injective P ρ (dense_denseInverse P ρ x)
      exact ⟨x, show denseInverse P ρ x ∈ U by rw [this]; exact ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨denseInverse P ρ x, hx, dense_denseInverse P ρ x⟩
  have hopen : IsOpenMap pmap := by
    intro U hU
    have hU' : IsOpen (denseTorusPoint P ρ '' U) := by
      rw [himage]
      exact (torusPart P ρ).isOpen.isOpenMap_subtype_val _
        (hU.preimage (denseInverse_holomorphic P ρ).continuous)
    have : pmap '' U = Subtype.val ⁻¹'
        (filledMk P (scaledCorrection C a) ρ hρ '' (denseTorusPoint P ρ '' U)) := by
      ext ⟨y, hy⟩; constructor
      · rintro ⟨t, ht, hty⟩
        rw [← hty]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hty⟩
        exact ⟨t, ht, Subtype.ext hty⟩
    rw [this]
    exact (isOpenMap_quotient_mk'_mul _ hU').preimage continuous_subtype_val
  have hsurj : Function.Surjective pmap := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨t, ht⟩ := exists_dense P x (hy : toricHeight P.fan P.heightOne x.val ≠ 0)
    exact ⟨t, Subtype.ext (congrArg (filledMk P (scaledCorrection C a) ρ hρ) ht)⟩
  have horbit : ∀ x y : ToricOpen g D.radius, pmap x = pmap y ↔
      ∃ γ : Multiplicative (Fin g → ℤ), y = γ • x := by
    intro x y
    constructor
    · intro h
      have h' : filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ x) =
          filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ y) := congrArg Subtype.val h
      obtain ⟨m, hm⟩ := Quotient.exact h'
      refine ⟨m, dense_injective P ρ ?_⟩
      have := cusp_smul_eq P C F ha m x
      rw [this, ← hm, inv_smul_smul]
    · rintro ⟨γ, rfl⟩
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨γ, ?_⟩
      show γ • denseTorusPoint P ρ (γ • x) = denseTorusPoint P ρ x
      rw [cusp_smul_eq P C F ha γ x, smul_inv_smul]
  let Φ := ComplexManifold.orbitHomeomorph pmap hcont hopen hsurj horbit
  have hΦmk : ∀ t, Φ (cuspToricMk D t) = pmap t := fun t => rfl
  -- holomorphy of the comparison
  have hpmap : ContMDiff 𝓘(ℂ, (Fin g → ℂ) × ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 pmap := by
    refine (ComplexManifold.holomorphic_into_open_iff (puncturedOpen P (scaledCorrection C a) ρ hρ) _).mpr ?_
    exact (F.quotient_holomorphic a ha).comp (dense_holomorphic P ρ)
  have hΦ : Hol (cuspToricAtlas D).charts
      (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (puncturedOpen P (scaledCorrection C a) ρ hρ)) Φ := by
    exact (ComplexManifold.holomorphic_quotient_iff hcov (cuspToricAction_holomorphic D) Φ).mpr hpmap
  let r : torusPart P ρ → puncturedOpen P (scaledCorrection C a) ρ hρ := fun x =>
    ⟨filledMk P (scaledCorrection C a) ρ hρ x.val, by
      show toricHeight P.fan P.heightOne x.val.val ≠ 0
      exact x.property⟩
  have hr : IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1 r :=
    ComplexManifold.IsLocalDiffeomorph.restrictOpens (F.quotient_local a ha) (torusPart P ρ)
      (puncturedOpen P (scaledCorrection C a) ρ hρ) (fun x hx => by
        show toricHeight P.fan P.heightOne x.val ≠ 0
        exact hx)
  have hΦr : ∀ x, Φ.symm (r x) = cuspToricMk D (denseInverse P ρ x) := by
    intro x
    apply Φ.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    show filledMk P (scaledCorrection C a) ρ hρ x.val =
      filledMk P (scaledCorrection C a) ρ hρ (denseTorusPoint P ρ (denseInverse P ρ x))
    rw [dense_denseInverse]
  have hΦ' : Hol (inferInstance : ChartedSpace (Fin (g+1) → ℂ) (puncturedOpen P (scaledCorrection C a) ρ hρ))
      (cuspToricAtlas D).charts Φ.symm := by
    let _ := (cuspToricAtlas D).charts
    intro y
    obtain ⟨⟨y', hy'⟩, rfl⟩ := hsurj y
    have hx : toricHeight P.fan P.heightOne (denseTorusPoint P ρ ⟨y', hy'⟩).val ≠ 0 := by
      rw [toricHeight_dense]; exact norm_pos_iff.mp hy'.2.1
    let x : torusPart P ρ := ⟨denseTorusPoint P ρ ⟨y', hy'⟩, hx⟩
    have hrx : r x = pmap ⟨y', hy'⟩ := rfl
    rw [← hrx]
    refine ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hr x) ?_
    have h1 : ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, (Fin g → ℂ) × ℂ) 1
        (cuspToricMk D ∘ denseInverse P ρ) :=
      (cuspToricMk_localBiholomorphic D).contMDiff.comp (denseInverse_holomorphic P ρ)
    refine (h1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => ?_)
    exact hΦr x'
  let _ := (cuspLogAtlas D).charts
  let _ := (cuspToricAtlas D).charts
  refine ⟨(cuspExponentiation D).trans Φ, ⟨?_, ?_⟩, fun p => ⟨rfl, ?_⟩⟩
  · exact hΦ.comp (cuspExponentiation_biholomorphic D).1
  · exact (cuspExponentiation_biholomorphic D).2.comp hΦ'
  · change toricHeight P.fan P.heightOne (denseTorusPoint P ρ (cuspExpPoint D p)).val = _
    exact toricHeight_dense P (ρ := ρ) (cuspExpPoint D p)

end ComplexGeometry.CuspFilling
end
