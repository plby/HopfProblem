/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeClosedDisc
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
namespace W4W1.NativeMarkedNormalization
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => W4W1.NativeCompactifiedDomain.compactClosure
local notation "D" => W4W1.NativeCompactifiedDomain.finiteDomain
local notation "j" => W4W1.NativeCompactifiedDomain.domainHomeomorph
local notation "Δ" => Metric.ball (0 : ℂ) 1
local notation "B" => Metric.closedBall (0 : ℂ) 1

/-- The supplied closed-disc extension, punctured at its infinity mark, has the
same ordered normalization and full inverse, strata and coordinate receipts.

This is the charged substitution of the reviewed three-marked normalization
proof (C1–C7). It retains the supplied maps and uses the committed generic
Mobius inverse and topology results. No independent analytic realization or
global complex-structure assertion is made. -/
theorem marked_normalization
    (e : T ≃ₜ Δ) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ))
    (hf : DifferentiableOn ℂ f T)
    (H : K ≃ₜ B)
    (hHf : ∀ z : T, (H (j z) : ℂ) = f z)
    (hHlt : ∀ x : K, ‖(H x : ℂ)‖ < 1 ↔ x ∈ D)
    (hHeq : ∀ x : K, ‖(H x : ℂ)‖ = 1 ↔ x ∉ D)
    (p₀ p₁ pInf : K)
    (hp₀ : (p₀ : OnePoint ℂ) = (W4W1.NativeCornerThree.corner : OnePoint ℂ))
    (hp₁ : (p₁ : OnePoint ℂ) = (W4W1.NativeCornerFour.corner : OnePoint ℂ))
    (hpInf : (pInf : OnePoint ℂ) = OnePoint.infty)
    (hb₀ : p₀ ∉ D) (hb₁ : p₁ ∉ D) (hbInf : pInf ∉ D)
    (h01 : p₀ ≠ p₁) (h0i : p₀ ≠ pInf) (h1i : p₁ ≠ pInf)
    (hu₀ : ‖(H p₀ : ℂ)‖ = 1) (hu₁ : ‖(H p₁ : ℂ)‖ = 1)
    (huInf : ‖(H pInf : ℂ)‖ = 1) :
    let a := (H p₀ : ℂ)
    let b := (H p₁ : ℂ)
    let c := (H pInf : ℂ)
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    let k := RiemannSphere.MobiusCircle.orientation a b c
    let M := RiemannSphere.MobiusCircle.crossRatio a b c
    let R := fun w : ℂ => (w * c - d * a) / (w - d)
    let X := {x : K | x ≠ pInf}
    let P := RiemannSphere.closedOrientedHalfPlane k
    let U : Set X := {x | (x : K) ∈ D}
    let S : Set X := {x | (x : K) ∉ D}
    let V : Set ℂ := {w | 0 < k * w.im}
    let A : Set ℂ := {w | w.im = 0}
    let N : X ≃ₜ P :=
      TriangleRiemannNormalization.normalizationHomeomorph
        H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
    k ≠ 0 ∧
    (∀ x : X, (H (x : K) : ℂ) ≠ c ∧
      ((H (x : K) : ℂ) - c) * (b - a) ≠ 0 ∧
      (N x : ℂ) = M (H (x : K))) ∧
    (∀ w : P, (w : ℂ) ≠ d ∧ R (w : ℂ) ≠ c ∧
      ∃ hR : ‖R (w : ℂ)‖ ≤ 1,
        (N.symm w : K) =
          H.symm ⟨R (w : ℂ),
            by simpa only [Metric.mem_closedBall, dist_zero_right] using hR⟩ ∧
        H.symm ⟨R (w : ℂ),
            by simpa only [Metric.mem_closedBall, dist_zero_right] using hR⟩ ≠ pInf) ∧
    Continuous N ∧ Continuous N.symm ∧
    (∀ x : X, N.symm (N x) = x) ∧
    (∀ w : P, N (N.symm w) = w) ∧
    (N ⟨p₀, h0i⟩ : ℂ) = 0 ∧ (N ⟨p₁, h1i⟩ : ℂ) = 1 ∧
    (∀ x : X, (0 < k * (N x : ℂ).im ↔ (x : K) ∈ D) ∧
      ((N x : ℂ).im = 0 ↔ (x : K) ∉ D)) ∧
    (fun x : X => (N x : ℂ)) ⁻¹' V = U ∧
    (fun x : X => (N x : ℂ)) ⁻¹' A = S ∧
    (fun x : X => (N x : ℂ)) '' U = V ∧
    (fun x : X => (N x : ℂ)) '' S = A ∧
    interior P = V ∧ frontier P = A ∧
    (∀ z : T, ∃ hz : (j z : K) ≠ pInf,
      ‖f z‖ < 1 ∧ f z ≠ c ∧ (f z - c) * (b - a) ≠ 0 ∧
      (N ⟨j z, hz⟩ : ℂ) = M (f z) ∧
      (N ⟨j z, hz⟩ : ℂ) =
        ((f z - a) * (b - c)) / ((f z - c) * (b - a))) := by
  classical
  dsimp only
  let a := (H p₀ : ℂ)
  let b := (H p₁ : ℂ)
  let c := (H pInf : ℂ)
  let d := RiemannSphere.MobiusCircle.coefficient a b c
  let k := RiemannSphere.MobiusCircle.orientation a b c
  let M := RiemannSphere.MobiusCircle.crossRatio a b c
  let R := fun w : ℂ => (w * c - d * a) / (w - d)
  let X := {x : K | x ≠ pInf}
  let P := RiemannSphere.closedOrientedHalfPlane k
  let U : Set X := {x | (x : K) ∈ D}
  let S : Set X := {x | (x : K) ∉ D}
  let V : Set ℂ := {w | 0 < k * w.im}
  let A : Set ℂ := {w | w.im = 0}
  -- C1: apply the existing FREE input receipts at THIS H's ordered marks.
  have hab : a ≠ b := TriangleRiemannNormalization.discCoordinate_ne H h01
  have hac : a ≠ c := TriangleRiemannNormalization.discCoordinate_ne H h0i
  have hbc : b ≠ c := TriangleRiemannNormalization.discCoordinate_ne H h1i
  have hk : k ≠ 0 := RiemannSphere.MobiusCircle.orientation_ne_zero
    hu₀ hu₁ huInf hab.symm hbc hac
  obtain ⟨hforward, hreverse, hplanesM, hplanesR, hdim, hdneg, hRP,
    hMP, hclosedM, hclosedR, hclosedImageM, hclosedImageR, hRstrata,
    hImageU, hImageV, hImageS, hImageA, hPreU, hPreS, hPreV, hPreA,
    hCM, hCR, hCMsub, hCRsub, hG, hGs⟩ :=
    RiemannSphere.closedDiscHalfPlaneHomeomorph_inverse_receipt
      a b c hab hac hbc hu₀ hu₁ huInf
  -- C2/F12: the same H restricted at the same pole, both coordinates.
  let J : X ≃ₜ RiemannSphere.closedDiscWithoutPole c :=
    TriangleRiemannNormalization.punctureHomeomorph H pInf
  have hJ (x : X) : (J x : ℂ) = (H (x : K) : ℂ) := rfl
  have hHx (x : X) : (H (x : K) : ℂ) ≠ c :=
    TriangleRiemannNormalization.discCoordinate_ne H x.property
  have hJinv (y : RiemannSphere.closedDiscWithoutPole c) :
      (J.symm y : K) =
        H.symm ⟨(y : ℂ),
          by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property.1⟩ := by
    apply H.injective
    apply Subtype.ext
    rw [Homeomorph.apply_symm_apply]
    exact (hJ (J.symm y)).symm.trans
      (congrArg Subtype.val (J.apply_symm_apply y))
  have hJinverse_exclusion (y : RiemannSphere.closedDiscWithoutPole c) :
      H.symm ⟨(y : ℂ),
        by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property.1⟩ ≠ pInf := by
    rw [← hJinv y]
    exact (J.symm y).property
  have hJcontinuous : Continuous J ∧ Continuous J.symm :=
    ⟨J.continuous, J.symm.continuous⟩
  have hJlaws : (∀ x : X, J.symm (J x) = x) ∧
      (∀ y : RiemannSphere.closedDiscWithoutPole c, J (J.symm y) = y) :=
    ⟨J.symm_apply_apply, J.apply_symm_apply⟩
  -- C3/F13: existing composition, no fresh H or normalization choice.
  let G : RiemannSphere.closedDiscWithoutPole c ≃ₜ P :=
    RiemannSphere.closedDiscHalfPlaneHomeomorph hab hac hbc hu₀ hu₁ huInf
  let N : X ≃ₜ P := TriangleRiemannNormalization.normalizationHomeomorph
    H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
  have hNcomposition : N = J.trans G := rfl
  have hN (x : X) : (N x : ℂ) = M (H (x : K)) :=
    TriangleRiemannNormalization.normalizationHomeomorph_apply
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf x
  have hNforward (x : X) :
      (H (x : K) : ℂ) ≠ c ∧ ((H (x : K) : ℂ) - c) * (b - a) ≠ 0 ∧
        (N x : ℂ) = M (H (x : K)) :=
    ⟨hHx x, (hforward (H (x : K)) (hHx x)).1, hN x⟩
  have hNinverse_coord (w : P) (hr : ‖R (w : ℂ)‖ ≤ 1) :
      (N.symm w : K) =
        H.symm ⟨R (w : ℂ),
          by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩ := by
    rw [hNcomposition, Homeomorph.symm_trans_apply, hJinv]
    apply congrArg H.symm
    apply Subtype.ext
    exact hGs w
  have hNinverse (w : P) :
      (w : ℂ) ≠ d ∧ R (w : ℂ) ≠ c ∧
      ∃ hr : ‖R (w : ℂ)‖ ≤ 1,
        (N.symm w : K) =
          H.symm ⟨R (w : ℂ),
            by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩ ∧
        H.symm ⟨R (w : ℂ),
            by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩ ≠ pInf := by
    have hw := hRP (w : ℂ) w.property
    refine ⟨hw.1, hw.2.2, hw.2.1, hNinverse_coord w hw.2.1, ?_⟩
    rw [← hNinverse_coord w hw.2.1]
    exact (N.symm w).property
  -- C4: cubic/quartic order comes from the actual mark-coordinate binders.
  have hfirst : (N ⟨p₀, h0i⟩ : ℂ) = 0 :=
    TriangleRiemannNormalization.normalizationHomeomorph_first
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
  have hsecond : (N ⟨p₁, h1i⟩ : ℂ) = 1 :=
    TriangleRiemannNormalization.normalizationHomeomorph_second
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
  -- C5: retain intermediate norm coordinates as well as actual domain iff.
  have hstrict_norm (x : X) : 0 < k * (N x : ℂ).im ↔ ‖(H (x : K) : ℂ)‖ < 1 :=
    TriangleRiemannNormalization.normalizationHomeomorph_strict_iff
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf x
  have hRcoordinate (x : X) : R (N x : ℂ) = (H (x : K) : ℂ) := by
    rw [hN x]
    exact (hforward (H (x : K)) (hHx x)).2.2.2.2
  have hreal_norm (x : X) : (N x : ℂ).im = 0 ↔ ‖(H (x : K) : ℂ)‖ = 1 := by
    have hh := (hRstrata (N x : ℂ) (N x).property).2
    change (‖R (N x : ℂ)‖ = 1 ∧ R (N x : ℂ) ≠ c) ↔ (N x : ℂ).im = 0 at hh
    rw [hRcoordinate x] at hh
    exact ⟨fun h => (hh.mpr h).1, fun h => hh.mp ⟨h, hHx x⟩⟩
  have hstrict (x : X) : 0 < k * (N x : ℂ).im ↔ (x : K) ∈ D :=
    (hstrict_norm x).trans (hHlt x)
  have hreal (x : X) : (N x : ℂ).im = 0 ↔ (x : K) ∉ D :=
    (hreal_norm x).trans (hHeq x)
  have hpreV : (fun x : X => (N x : ℂ)) ⁻¹' V = U := by
    ext x
    exact hstrict x
  have hpreA : (fun x : X => (N x : ℂ)) ⁻¹' A = S := by
    ext x
    exact hreal x
  -- C6: surjectivity supplies BOTH converse image inclusions.
  have himageV : (fun x : X => (N x : ℂ)) '' U = V := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hstrict x).mpr hx
    · intro hw
      have hwP : w ∈ P :=
        show 0 ≤ k * w.im from le_of_lt (show 0 < k * w.im from hw)
      let y : P := ⟨w, hwP⟩
      refine ⟨N.symm y, ?_, ?_⟩
      · apply (hstrict (N.symm y)).mp
        change 0 < k * w.im at hw
        simpa only [Homeomorph.apply_symm_apply] using hw
      · exact congrArg Subtype.val (N.apply_symm_apply y)
  have himageA : (fun x : X => (N x : ℂ)) '' S = A := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hreal x).mpr hx
    · intro hw
      have hwP : w ∈ P := by
        change 0 ≤ k * w.im
        rw [show w.im = 0 from hw, mul_zero]
      let y : P := ⟨w, hwP⟩
      refine ⟨N.symm y, ?_, ?_⟩
      · apply (hreal (N.symm y)).mp
        change w.im = 0 at hw
        simpa only [Homeomorph.apply_symm_apply] using hw
      · exact congrArg Subtype.val (N.apply_symm_apply y)
  have htop := RiemannSphere.closedOrientedHalfPlane_topology k hk
  -- C7: original f has strict norm, avoids c, and retains the full formula.
  have htriangle (z : T) : ∃ hz : (j z : K) ≠ pInf,
      ‖f z‖ < 1 ∧ f z ≠ c ∧ (f z - c) * (b - a) ≠ 0 ∧
      (N ⟨j z, hz⟩ : ℂ) = M (f z) ∧
      (N ⟨j z, hz⟩ : ℂ) =
        ((f z - a) * (b - c)) / ((f z - c) * (b - a)) := by
    have hjD : (j z : K) ∈ D := (j z).property
    have hz : (j z : K) ≠ pInf := fun h => hbInf (h ▸ hjD)
    have hfn : ‖f z‖ < 1 := by
      rw [← hHf z]
      exact (hHlt (j z)).mpr hjD
    have hfc : f z ≠ c := by
      intro h
      rw [h, huInf] at hfn
      exact lt_irrefl 1 hfn
    have hformula : (N ⟨j z, hz⟩ : ℂ) = M (f z) := by
      rw [hN, hHf z]
    exact ⟨hz, hfn, hfc, (hforward (f z) hfc).1, hformula, hformula⟩
  exact ⟨hk, hNforward, hNinverse, N.continuous, N.symm.continuous,
    N.symm_apply_apply, N.apply_symm_apply, hfirst, hsecond,
    fun x => ⟨hstrict x, hreal x⟩, hpreV, hpreA, himageV, himageA,
    htop.1, htop.2, htriangle⟩

end W4W1.NativeMarkedNormalization
