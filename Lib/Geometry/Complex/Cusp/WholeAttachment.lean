/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Uniformization

/-!
# Attaching a whole logarithmic cusp quotient

Any complex manifold biholomorphic to the logarithmic quotient of the restricted periods of a
filling is biholomorphic to the punctured open part of the filled cap, compatibly with the
exponential parametrisation (`RealizationFunctor.PeriodRealization.wholeCuspAttachment`): compose
the given biholomorphism with the punctured uniformization.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace PeriodRealization

open ComplexGeometry

/-- A manifold biholomorphic to the logarithmic quotient of the restricted periods is
biholomorphic to the punctured filled cap, with exponential values on logarithmic points. -/
theorem wholeCuspAttachment {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C : ComplexGeometry.CuspFilling.Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (F : ComplexGeometry.CuspFilling.FillingData P C ρ hρ ε)
    (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε))
    {U : Type v} [TopologicalSpace U] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (aU : Atlas E U)
    (b : U ≃ₜ CuspLogQuotient (ComplexGeometry.CuspFilling.restrictedPeriods P C ρ hρ ε F a ha))
    (hb : Bihol aU.charts (cuspLogAtlas (ComplexGeometry.CuspFilling.restrictedPeriods P C ρ hρ ε F a ha)).charts b) :
    let D := ComplexGeometry.CuspFilling.restrictedPeriods P C ρ hρ ε F a ha
    letI := (F.atlas a ha).charts
    ∃ e : U ≃ₜ ComplexGeometry.CuspFilling.puncturedOpen P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ,
      Bihol aU.charts (inferInstance : ChartedSpace (Fin (g+1) → ℂ)
        (ComplexGeometry.CuspFilling.puncturedOpen P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ)) e ∧
      ∀ p : LogStrip (cuspHeight D) × (Fin g → ℂ),
        (e (b.symm (cuspLogMk D p))).val =
          ComplexGeometry.CuspFilling.filledMk P (ComplexGeometry.CuspFilling.scaledCorrection C a) ρ hρ
            (ComplexGeometry.CuspFilling.denseTorusPoint P ρ (ComplexGeometry.cuspExpPoint D p)) := by
  intro D
  letI := (F.atlas a ha).charts
  obtain ⟨u, hu, hval⟩ := ComplexGeometry.CuspFilling.punctured_uniformization P C ρ hρ ε F a ha
  refine ⟨b.trans u, Bihol.trans _ _ _ hb hu, fun p => ?_⟩
  change (u (b (b.symm (cuspLogMk D p)))).val = _
  rw [b.apply_symm_apply]
  exact (hval p).1

end PeriodRealization

end RealizationFunctor
