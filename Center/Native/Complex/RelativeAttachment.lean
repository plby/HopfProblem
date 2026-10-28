/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspReceipt

/-! # Relative filled comparisons and the native zero framing -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
def nativeRestrictedUnits (c : ℂ) (hc : AdmissibleConstant c) (ρ : ℝ)
    (hρ : ρ ≤ (nativeCuspPeriodData c hc).radius) : HolomorphicUnitCocycle 2 ρ where
  value := (nativeUnits c hc).value
  holomorphic := by
    intro ell j
    exact ((nativeUnits c hc).holomorphic ell j).mono (Metric.ball_subset_ball hρ)
  nonzero := by
    intro ell q hq j
    exact (nativeUnits c hc).nonzero ell q (hq.trans_le hρ) j
  zero := by
    intro q hq j
    exact (nativeUnits c hc).zero q (hq.trans_le hρ) j
  add := by
    intro ell μ q hq j
    exact (nativeUnits c hc).add ell μ q (hq.trans_le hρ) j
def nativeFilledToricAction (c : ℂ) (hc : AdmissibleConstant c) (ρ : ℝ)
    (hρ : ρ ≤ (nativeCuspPeriodData c hc).radius) :
    MulAction (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne ρ) where
  smul g p := correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    ρ (nativeRestrictedUnits c hc ρ hρ) g.toAdd p
  one_smul := by
    intro p
    exact (correctedToricAction_laws nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
      ρ (nativeRestrictedUnits c hc ρ hρ) 0 0 p).1
  mul_smul := by
    intro g h p
    exact (correctedToricAction_laws nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
      ρ (nativeRestrictedUnits c hc ρ hρ) g.toAdd h.toAdd p).2.1
structure C5CorrectedFilling (c : ℂ) (hc : AdmissibleConstant c) where
  radius : ℝ
  positive : 0 < radius
  smaller : radius < (nativeCuspPeriodData c hc).radius
  free : letI := nativeFilledToricAction c hc radius (le_of_lt smaller)
    IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne radius)
  proper_action : letI := nativeFilledToricAction c hc radius (le_of_lt smaller)
    ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne radius)
  Space : Type
  [topology : TopologicalSpace Space]
  hausdorff : T2Space Space
  secondCountable : SecondCountableTopology Space
  quotient : letI := nativeFilledToricAction c hc radius (le_of_lt smaller)
    MulAction.orbitRel.Quotient (Multiplicative (Fin 2 → ℤ))
      (ToricTube nativeSmoothFan nativeFanHeightOne radius) ≃ₜ Space
  atlas : Atlas (Fin 3 → ℂ) Space
  quotient_holomorphic : letI := nativeFilledToricAction c hc radius (le_of_lt smaller)
    Hol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne radius).charts atlas.charts
      (fun p => quotient (Quotient.mk _ p))
  height : Space → Metric.ball (0:ℂ) radius
  height_formula : letI := nativeFilledToricAction c hc radius (le_of_lt smaller)
    ∀ p, (height (quotient (Quotient.mk _ p))).val=toricHeight nativeSmoothFan nativeFanHeightOne p.val
  proper_height : IsProperMap height
  holomorphic_height : Hol atlas.charts complexCharts (fun x => (height x).val)
  height_charts : ∀ x : Space, ∃ φ : OpenPartialHomeomorph Space (Fin 3 → ℂ),
    x ∈ φ.source ∧ HolOn atlas.charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) φ φ.source ∧
    HolOn (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) atlas.charts φ.symm φ.target ∧
    ∀ y ∈ φ.source, (height y).val=∏ i, φ y i
  punctured : {x : Space // (height x).val ≠ 0} ≃ₜ
    {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < radius}
  punctured_over_disc : ∀ x, correctedCuspHeight hc (punctured x).val=(height x.val).val
  punctured_biholomorphic :
    Bihol (E := Fin 3 → ℂ) (F := (Fin 2 → ℂ) × ℂ)
      (by
        letI := atlas.charts
        exact inferInstanceAs (ChartedSpace (Fin 3 → ℂ)
          (⟨{x | (height x).val ≠ 0},by exact isOpen_ne.preimage holomorphic_height.continuous⟩ : TopologicalSpace.Opens Space)))
      (by
        letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
        exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
          (⟨{q | ‖correctedCuspHeight hc q‖ < radius},by
            have hh : Continuous (correctedCuspHeight hc) :=
              (continuous_snd.comp continuous_subtype_val).quotient_lift _
            exact isOpen_lt hh.norm continuous_const⟩ :
            TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) punctured

end Center.Native.Complex



namespace Center.Native.Complex
open ComplexGeometry
def NativeFilledNeighborhood (ρ : ℝ) :=
  {x : Center.Native.ToricCap.Cap // ‖Center.Native.ToricCap.capHeight x‖ < ρ}
instance nativeFilledNeighborhoodTopology (ρ : ℝ) : TopologicalSpace (NativeFilledNeighborhood ρ) :=
  inferInstanceAs (TopologicalSpace {x : Center.Native.ToricCap.Cap // ‖Center.Native.ToricCap.capHeight x‖ < ρ})
structure C5RelativeFilledComparison (c : ℂ) (hc : AdmissibleConstant c)
    (P : NativeAnnularParameters c) where
  filling : C5CorrectedFilling c hc
  radius : ℝ
  outer_lt : P.outer < radius
  radius_le_one : radius ≤ 1
  annulus_in_filling : ∀ q : CorrectedAnnulus P hc, ‖correctedCuspHeight hc q.val‖ < filling.radius
  comparison : letI := filling.topology
    NativeFilledNeighborhood radius ≃ₜ filling.Space
  restriction : letI := filling.topology
    ∀ x : NativeCapAnnulus P,
    comparison ⟨x.val,by exact x.property.2.trans outer_lt⟩ =
      (filling.punctured.symm ⟨(nativeAnnularComparison P hc x).val,by exact annulus_in_filling (nativeAnnularComparison P hc x)⟩).val
def C5RelativeFilledComparison.punctured {c : ℂ} {hc : AdmissibleConstant c}
    {P : NativeAnnularParameters c} (S : C5RelativeFilledComparison c hc P)
    (q : CorrectedAnnulus P hc) : S.filling.Space :=
  letI := S.filling.topology
  (S.filling.punctured.symm ⟨q.val,S.annulus_in_filling q⟩).val
theorem relativeFilledComparison_zero_framing (c : ℂ) (hc : AdmissibleConstant c)
    (P : NativeAnnularParameters c) (S : C5RelativeFilledComparison c hc P) :
    ∃ H : Set.Icc (0:ℝ) 1 → (NativeBoundaryAnnulus P ≃ₜ NativeBoundaryAnnulus P),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus P => H p.1 p.2) ∧ Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus P => (H p.1).symm p.2) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ ∧ H ⟨1,by constructor <;> norm_num⟩=nativeBoundaryComparison P hc ∧
      (∀ p : NativeBoundaryAnnulus P,
        S.comparison ⟨nativeAnnularCollar P p,by exact (nativeCollarAnnulusHomeomorph P p).property.2.trans S.outer_lt⟩=
          S.punctured (nativeHolomorphicCuspIdentification P hc (nativeCuspAnnulusHomeomorph P (H ⟨1,by constructor <;> norm_num⟩ p)))) ∧
      ∀ r : Set.Ioo P.inner P.outer,
        nativeRealCoinvariantEquiv (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
          (nativeBoundaryTranslation P hc r))= ![0,0] := by
  obtain ⟨H,hH,hInv,h0,h1,_,_⟩ := nativeBoundaryComparison_isotopy P hc
  refine ⟨H,hH,hInv,h0,h1,?_,fun r => (nativeBoundaryTranslation_zero P hc r).2.2⟩
  intro p
  have he : nativeHolomorphicCuspIdentification P hc
      (nativeCuspAnnulusHomeomorph P (nativeBoundaryComparison P hc p))=
      nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P p) := by
    simp only [nativeBoundaryComparison,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  rw [h1,he]
  exact S.restriction (nativeCollarAnnulusHomeomorph P p)
end Center.Native.Complex
end
