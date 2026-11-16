/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeBoundaryLimits
import Lib.Topology.Compactification.BoundaryLimits

noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open W4W1.NativeCompactifiedDomain
namespace W4W1.NativeClosedDisc
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => compactClosure
local notation "D" => finiteDomain
local notation "Δ" => Metric.ball (0 : ℂ) 1
local notation "B" => Metric.closedBall (0 : ℂ) 1
local notation "V" => ((Subtype.val : B → ℂ) ⁻¹' Δ)
local notation "c₀" => W4W1.NativeCornerThree.corner
local notation "c₁" => W4W1.NativeCornerFour.corner

/-- The supplied disc map extends to one closed-disc homeomorphism, with full
continuous-extension uniqueness and the ordered cubic/quartic/infinity marks.
This is the CHARGED application of the general compactification theorem:
canonical Closed-disc textbook §§1–4, factors I1–I2, F1–F6 and C1–C10.
The analytic map is supplied, not asserted to exist; the conclusion is its
topological compactification, not a global analytic realization. -/
theorem closed_disc_extension (e : T ≃ₜ Δ) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T) :
    let E : D ≃ₜ Δ := domainHomeomorph.symm.trans e
    ∃ H : K ≃ₜ B,
      (∀ u : D, (H u : ℂ) = (E u : ℂ)) ∧
      (∀ z : T, (H (domainHomeomorph z) : ℂ) = f z) ∧
      Continuous (fun x : K => (H x : ℂ)) ∧
      (∀ Q : K → ℂ, Continuous Q → (∀ u : D, Q u = (E u : ℂ)) →
        Q = fun x => (H x : ℂ)) ∧
      (∀ Q : K → ℂ, Continuous Q →
        (∀ z : T, Q (domainHomeomorph z) = f z) → Q = fun x => (H x : ℂ)) ∧
      H ⁻¹' V = D ∧ H '' Dᶜ = Vᶜ ∧
      (∀ x : K, ‖(H x : ℂ)‖ < 1 ↔ x ∈ D) ∧
      (∀ x : K, ‖(H x : ℂ)‖ = 1 ↔ x ∉ D) ∧
      (∀ (x : K), x ∉ D → ∀ ζ : ℂ, ‖ζ‖ = 1 →
        Tendsto (fun u : D => (E u : ℂ)) (comap Subtype.val (𝓝 x)) (𝓝 ζ) →
        Tendsto (fun w : Δ => (E.symm w : K)) (comap Subtype.val (𝓝 ζ)) (𝓝 x) →
        (H x : ℂ) = ζ) ∧
      ∃ p₀ p₁ pInf : K,
        (p₀ : OnePoint ℂ) = (c₀ : OnePoint ℂ) ∧
        (p₁ : OnePoint ℂ) = (c₁ : OnePoint ℂ) ∧
        (pInf : OnePoint ℂ) = OnePoint.infty ∧
        p₀ ∉ D ∧ p₁ ∉ D ∧ pInf ∉ D ∧
        p₀ ≠ p₁ ∧ p₀ ≠ pInf ∧ p₁ ≠ pInf ∧
        ‖(H p₀ : ℂ)‖ = 1 ∧ ‖(H p₁ : ℂ)‖ = 1 ∧ ‖(H pInf : ℂ)‖ = 1 ∧
        (H p₀ : ℂ) ≠ (H p₁ : ℂ) ∧ (H p₀ : ℂ) ≠ (H pInf : ℂ) ∧
        (H p₁ : ℂ) ≠ (H pInf : ℂ) := by
  classical
  dsimp only
  let E : D ≃ₜ Δ := domainHomeomorph.symm.trans e
  obtain ⟨hTo, hTne, hKc, hKcompact, hKt2, hDo, hDd⟩ := topology_properties
  letI : CompactSpace K := hKcompact
  letI : T2Space K := hKt2
  -- C1: the actual composite and both inverse/coordinate identities.
  have hE (u : D) : E u = e (domainHomeomorph.symm u) := rfl
  have hEinv (w : Δ) : E.symm w = domainHomeomorph (e.symm w) := rfl
  have hEj (z : T) : (E (domainHomeomorph z) : ℂ) = f z := by
    simpa only [E, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using (he z).symm
  have hj := domainHomeomorph_coordinates
  have hAssembly := W4W1.NativeBoundaryLimits.disc_boundary_limits e f he hf
  -- F2/F3: existing nonbottom and uniqueness applications, never generic axioms.
  have hND (x : K) : NeBot (comap (Subtype.val : D → K) (𝓝 x)) :=
    hDd.isDenseInducing_val.comap_nhds_neBot x
  have restricted (Q : K → ℂ) (hQ : Continuous Q) (x : K) :
      Tendsto (fun u : D => Q u) (comap Subtype.val (𝓝 x)) (𝓝 (Q x)) :=
    (hQ.tendsto x).comp tendsto_comap
  have unique (Q R : K → ℂ) (hQ : Continuous Q) (hR : Continuous R)
      (hQR : ∀ u : D, Q u = R u) : Q = R := by
    funext x
    have hfun : (fun u : D => Q u) = (fun u : D => R u) := funext hQR
    exact tendsto_nhds_unique' (hND x) (restricted Q hQ x)
      (hfun.symm ▸ restricted R hR x)
  -- F5: closed-disc compactness, relative open-density and exact complement.
  -- The closure-of-ball supplier expresses the canonical radial approximation
  -- (1 - 1/(n+2))w → w by points of strictly smaller norm.
  have hBc : IsCompact B := isCompact_closedBall (0 : ℂ) 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  have hBt2 : T2Space B := inferInstance
  have hVo : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
  have hVimage : (Subtype.val : B → ℂ) '' V = Δ := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hw; exact ⟨⟨w, Metric.ball_subset_closedBall hw⟩, hw, rfl⟩
  have hVd : Dense V := by
    rw [Subtype.dense_iff, hVimage, closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  have hVcomp (w : B) : w ∉ V ↔ ‖(w : ℂ)‖ = 1 := by
    have hw : ‖(w : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
    change ¬ (w : ℂ) ∈ Δ ↔ _
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using
      (show 1 ≤ ‖(w : ℂ)‖ ↔ ‖(w : ℂ)‖ = 1 from ⟨fun h => le_antisymm hw h, fun h => h.ge⟩)
  -- Identify the nested interior with the original open disc.
  let q : V ≃ₜ Δ := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (show Δ ⊆ range (Subtype.val : B → ℂ) from
      fun w hw => ⟨⟨w, Metric.ball_subset_closedBall hw⟩, rfl⟩)
  let g : D ≃ₜ V := E.trans q.symm
  have hq (w : V) : (q w : ℂ) = ((w : B) : ℂ) := rfl
  have hqs (w : Δ) : ((q.symm w : B) : ℂ) = (w : ℂ) := by
    exact congrArg Subtype.val (q.apply_symm_apply w)
  have hg (u : D) : ((g u : B) : ℂ) = (E u : ℂ) := hqs (E u)
  have hgi (w : V) : (g.symm w : K) = (E.symm (q w) : K) := rfl
  -- F6 target iff: retain BOTH directions, with the same chosen unit point.
  have target_transport (x : K) (ζ : B) :
      Tendsto (fun u : D => (g u : B)) (comap Subtype.val (𝓝 x)) (𝓝 ζ) ↔
      Tendsto (fun u : D => (E u : ℂ)) (comap Subtype.val (𝓝 x)) (𝓝 (ζ : ℂ)) := by
    rw [tendsto_subtype_rng]
    simpa only [hg]
  -- F6 source iff: nested source neighborhoods and q give precisely the
  -- original subtype filter, not merely an implication of limits.
  have source_filter (ζ : B) :
      map q (comap (Subtype.val : V → B) (𝓝 ζ)) =
        comap (Subtype.val : Δ → ℂ) (𝓝 (ζ : ℂ)) := by
    have hc : comap q (comap (Subtype.val : Δ → ℂ) (𝓝 (ζ : ℂ))) =
        comap (Subtype.val : V → B) (𝓝 ζ) := by
      rw [nhds_subtype, comap_comap, comap_comap]
      rfl
    rw [← hc, map_comap_of_surjective q.surjective]
  have source_transport (x : K) (ζ : B) :
      Tendsto (fun w : V => (g.symm w : K)) (comap Subtype.val (𝓝 ζ)) (𝓝 x) ↔
      Tendsto (fun w : Δ => (E.symm w : K))
        (comap Subtype.val (𝓝 (ζ : ℂ))) (𝓝 x) := by
    rw [← source_filter ζ, tendsto_map'_iff]
    rfl
  -- The already committed assembly uses a total inverse only under nhdsWithin.
  -- Restricting it to Δ recovers the exact same subtype inverse, both ways.
  have inverse_representation (x : K) (ζ : ℂ) :
      Tendsto (RiemannBoundary.discHomeomorphInverse E) (𝓝[Δ] ζ) (𝓝 x) ↔
      Tendsto (fun w : Δ => (E.symm w : K)) (comap Subtype.val (𝓝 ζ)) (𝓝 x) := by
    rw [show 𝓝[Δ] ζ = map (Subtype.val : Δ → ℂ)
      (comap Subtype.val (𝓝 ζ)) by rw [subtype_coe_map_comap]; rfl,
      tendsto_map'_iff]
    have hm : (fun w : Δ => RiemannBoundary.discHomeomorphInverse E w) =
        (fun w : Δ => (E.symm w : K)) := by
      funext w
      exact RiemannBoundary.discHomeomorphInverse_of_mem E w.property
    change Tendsto (fun w : Δ => RiemannBoundary.discHomeomorphInverse E w) _ _ ↔ _
    rw [hm]
  -- C2/C3: assemble one pair and invoke the FULL general supplier once.
  have hb : ∀ x ∉ D, ∃ y : B, y ∉ V ∧
      Tendsto (fun u : D => (g u : B)) (comap Subtype.val (𝓝 x)) (𝓝 y) ∧
      Tendsto (fun w : V => (g.symm w : K)) (comap Subtype.val (𝓝 y)) (𝓝 x) := by
    intro x hx
    obtain ⟨ζ, hζ, hfor, hinv⟩ := hAssembly x hx
    let y : B := ⟨ζ, by simpa [hζ]⟩
    exact ⟨y, (hVcomp y).mpr hζ, (target_transport x y).mpr hfor,
      (source_transport x y).mpr ((inverse_representation x ζ).mp hinv)⟩
  obtain ⟨H, hH⟩ := Compactification.exists_homeomorph_of_paired_limits hDo hVo hDd hVd g hb
  have hHE (u : D) : (H u : ℂ) = (E u : ℂ) :=
    (congrArg Subtype.val (hH u)).trans (hg u)
  have hHf (z : T) : (H (domainHomeomorph z) : ℂ) = f z :=
    (hHE (domainHomeomorph z)).trans (hEj z)
  have hHc : Continuous (fun x : K => (H x : ℂ)) := continuous_subtype_val.comp H.continuous
  have hUniq (Q : K → ℂ) (hQ : Continuous Q) (hQE : ∀ u : D, Q u = (E u : ℂ)) :
      Q = fun x => (H x : ℂ) := unique Q _ hQ hHc (fun u => (hQE u).trans (hHE u).symm)
  have hUniqF (Q : K → ℂ) (hQ : Continuous Q)
      (hQf : ∀ z : T, Q (domainHomeomorph z) = f z) : Q = fun x => (H x : ℂ) := by
    apply hUniq Q hQ
    intro u
    simpa only [Homeomorph.apply_symm_apply] using
      (hQf (domainHomeomorph.symm u)).trans (hEj (domainHomeomorph.symm u)).symm
  -- F4/C5: image first, then exact preimage and whole complement image.
  have hImage : H '' D = V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hH ⟨x, hx⟩]; exact (g ⟨x, hx⟩).property
    · intro hy
      refine ⟨(g.symm ⟨y, hy⟩ : K), (g.symm ⟨y, hy⟩).property, ?_⟩
      exact (hH (g.symm ⟨y, hy⟩)).trans (congrArg Subtype.val (g.apply_symm_apply ⟨y, hy⟩))
  have hPre : H ⁻¹' V = D := by rw [← hImage]; exact Set.preimage_image_eq D H.injective
  have hCompl : H '' Dᶜ = Vᶜ := by rw [Set.image_compl_eq H.bijective, hImage]
  have hLt (x : K) : ‖(H x : ℂ)‖ < 1 ↔ x ∈ D := by
    have hh : H x ∈ V ↔ x ∈ D := Set.ext_iff.mp hPre x
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hh
  have hEq (x : K) : ‖(H x : ℂ)‖ = 1 ↔ x ∉ D := by
    rw [← hVcomp (H x)]
    exact not_congr (by simpa only [Set.mem_preimage] using Set.ext_iff.mp hPre x)
  -- C7: ANY paired unit witness is identified by the nonvacuous forward limit.
  have hAny (x : K) (hx : x ∉ D) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
      (hfor : Tendsto (fun u : D => (E u : ℂ)) (comap Subtype.val (𝓝 x)) (𝓝 ζ))
      (hinv : Tendsto (fun w : Δ => (E.symm w : K)) (comap Subtype.val (𝓝 ζ)) (𝓝 x)) :
      (H x : ℂ) = ζ := by
    have hl := restricted (fun x => (H x : ℂ)) hHc x
    have hm : (fun u : D => (H u : ℂ)) = (fun u : D => (E u : ℂ)) := funext hHE
    exact tendsto_nhds_unique' (hND x) (hm ▸ hl) hfor
  -- C8: the real coordinates are -1/2 and -1-sqrt(2)/2.
  -- Nonnegativity of sqrt(2) makes the latter strictly smaller.
  have corner_distinct : c₀ ≠ c₁ := by
    intro h
    have hr := congrArg Complex.re h
    change (-1 / 2 : ℝ) = -(1 + Real.sqrt 2 + 1) / 2 at hr
    linarith [Real.sqrt_nonneg 2]
  -- C8: memberships are actual committed geometry applications, not contracts.
  obtain ⟨hh, hfail, hcorners, hleft, hright, hamb, hnest, hdisj, hwitness⟩ := boundary_classification
  let p₀ : K := ⟨(c₀ : OnePoint ℂ), (closure_geometry.1 c₀).mpr hright.1⟩
  let p₁ : K := ⟨(c₁ : OnePoint ℂ), (closure_geometry.1 c₁).mpr hleft.1⟩
  let pInf : K := ⟨OnePoint.infty, closure_geometry.2.1⟩
  have hp₀ : p₀ ∉ D := fun h => hright.2.1 (RiemannBoundary.coe_mem_onePointDomain.mp h)
  have hp₁ : p₁ ∉ D := fun h => hleft.2.1 (RiemannBoundary.coe_mem_onePointDomain.mp h)
  have hpInf : pInf ∉ D := RiemannBoundary.infty_notMem_onePointDomain T
  have h01 : p₀ ≠ p₁ := fun h => corner_distinct (OnePoint.coe_injective (congrArg Subtype.val h))
  have h0i : p₀ ≠ pInf := fun h => OnePoint.coe_ne_infty c₀ (congrArg Subtype.val h)
  have h1i : p₁ ≠ pInf := fun h => OnePoint.coe_ne_infty c₁ (congrArg Subtype.val h)
  have hHinj : Function.Injective (fun x : K => (H x : ℂ)) := Subtype.val_injective.comp H.injective
  -- C9/C10: one H, all receipts, cubic/quartic/infinity in the fixed order.
  exact ⟨H, hHE, hHf, hHc, hUniq, hUniqF, hPre, hCompl, hLt, hEq, hAny,
    p₀, p₁, pInf, rfl, rfl, rfl, hp₀, hp₁, hpInf, h01, h0i, h1i,
    (hEq p₀).mpr hp₀, (hEq p₁).mpr hp₁, (hEq pInf).mpr hpInf,
    fun h => h01 (hHinj h), fun h => h0i (hHinj h), fun h => h1i (hHinj h)⟩

end W4W1.NativeClosedDisc
