/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeCompactifiedDomain
import W4W1.NativeStraightSides
import W4W1.NativeCircleSide
import W4W1.NativeCornerFour
import W4W1.NativeIdealCusp

noncomputable section
set_option autoImplicit false
open Filter Set Topology Complex
open W4W1.NativeCompactifiedDomain
namespace W4W1.NativeBoundaryLimits
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => compactClosure
local notation "D" => finiteDomain
local notation "Δ" => Metric.ball (0 : ℂ) 1

/-! Boundary assembly from CENTER_LCP_FREE_BOUNDARY_ASSEMBLY_TEXTBOOK.md.
The supplied disc map keeps its paired limits under the finite embedding and
nested subspace transports, then the six boundary cases exhaust the closure.
This conditional receipt asserts neither analytic realization nor a complex
structure on the six-sphere. -/

/-- The arbitrary supplied holomorphic disc homeomorphism has paired limits
at every boundary point of the native compactified domain. -/
theorem disc_boundary_limits (e : T ≃ₜ Δ) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T) :
    RiemannBoundary.DiscBoundaryLimits (domainHomeomorph.symm.trans e) := by
  let j : T ≃ₜ D := domainHomeomorph
  let E : D ≃ₜ Δ := j.symm.trans e
  -- G1: exact source-only neighborhood criterion.
  have G1 {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      (S : Set Y) (g : S → Z) (p : Y) (z : Z) :
      Tendsto g (comap (Subtype.val : S → Y) (𝓝 p)) (𝓝 z) ↔
        ∀ V ∈ 𝓝 z, ∃ U ∈ 𝓝 p, ∀ a : S, (a : Y) ∈ U → g a ∈ V := by
    simp only [Filter.tendsto_def, Filter.mem_comap, Set.subset_def, Set.mem_preimage]
  -- G2, including the explicit open ambient witness.
  have G2 {Y : Type} [TopologicalSpace Y] (B : Set Y) (S : Set B) (b : B) :
      comap (Subtype.val : S → B) (𝓝 b) =
        comap (fun a : S => ((a : B) : Y)) (𝓝 (b : Y)) := by
    rw [nhds_subtype, comap_comap]
    rfl
  have G2n {Y : Type} [TopologicalSpace Y] (B : Set Y) (b : B) (V : Set B) :
      V ∈ 𝓝 b ↔ ∃ O : Set Y, IsOpen O ∧ (b : Y) ∈ O ∧
        (Subtype.val : B → Y) ⁻¹' O ⊆ V := by
    rw [nhds_subtype, mem_comap]
    constructor
    · rintro ⟨U, hU, hUV⟩
      obtain ⟨O, hOU, hO, hb⟩ := mem_nhds_iff.mp hU
      exact ⟨O, hO, hb, fun a ha => hUV (hOU ha)⟩
    · rintro ⟨O, hO, hb, hOV⟩
      exact ⟨O, hO.mem_nhds hb, hOV⟩
  -- Computing source neighborhoods through a subspace gives the same limit, both ways.
  have G3 {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      (B : Set Y) (S : Set B) (b : B) (g : S → Z) (z : Z) :
      Tendsto g (comap (Subtype.val : S → B) (𝓝 b)) (𝓝 z) ↔
        Tendsto g (comap (fun a : S => ((a : B) : Y)) (𝓝 (b : Y))) (𝓝 z) := by
    rw [G2 B S b]
  -- A subtype-valued map converges exactly when its ambient values converge.
  have G4 {Y P : Type} [TopologicalSpace Y] (B : Set Y) (b : B)
      (l : Filter P) (h : P → B) :
      Tendsto h l (𝓝 b) ↔ Tendsto (fun a => (h a : Y)) l (𝓝 (b : Y)) :=
    tendsto_subtype_rng
  -- Embeddings identify open source neighborhoods with ambient relative neighborhoods.
  have G5 {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
      (k : A → Y) (hk : IsEmbedding k) (p : A)
      (U : Set A) (hU : IsOpen U) (hp : p ∈ U) :
      ∃ O : Set Y, IsOpen O ∧ k p ∈ O ∧ k ⁻¹' O = U ∧
        k '' U = Set.range k ∩ O := by
    obtain ⟨O, hO, hOU⟩ := hk.isInducing.isOpen_iff.mp hU
    refine ⟨O, hO, ?_, hOU, ?_⟩
    · change p ∈ k ⁻¹' O
      rwa [hOU]
    · rw [← hOU, Set.image_preimage_eq_inter_range, Set.inter_comm]
  have G5r {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
      (k : A → Y) (hk : IsEmbedding k) (p : A)
      (O : Set Y) (hO : IsOpen O) (hp : k p ∈ O) :
      IsOpen (k ⁻¹' O) ∧ p ∈ k ⁻¹' O := ⟨hO.preimage hk.continuous, hp⟩
  -- G6: dependent source subtype, exact filter conversion, both directions.
  have G6 {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y]
      [TopologicalSpace Z] (k : A → Y) (hk : IsEmbedding k)
      (S : Set A) (B : Set Y) (p : A) (hp : k p ∈ B)
      (hSB : ∀ a ∈ S, k a ∈ B) :
      let SB : Set B := {b | (b : Y) ∈ k '' S}
      let ks : S → SB := fun a => ⟨⟨k a, hSB a a.property⟩, ⟨a, a.property, rfl⟩⟩
      ∀ (g : S → Z) (g' : SB → Z) (z : Z), (∀ a, g' (ks a) = g a) →
      (Tendsto g (comap (Subtype.val : S → A) (𝓝 p)) (𝓝 z) ↔
        Tendsto g' (comap (Subtype.val : SB → B) (𝓝 (⟨k p, hp⟩ : B))) (𝓝 z)) := by
    dsimp only
    intro g g' z hgg
    let SB : Set B := {b | (b : Y) ∈ k '' S}
    let ks : S → SB := fun a => ⟨⟨k a, hSB a a.property⟩, ⟨a, a.property, rfl⟩⟩
    have hsurj : Function.Surjective ks := by
      intro b
      obtain ⟨a, ha, hab⟩ := b.property
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hab)⟩
    have hfilter : comap ks (comap (Subtype.val : SB → B)
        (𝓝 (⟨k p, hp⟩ : B))) = comap (Subtype.val : S → A) (𝓝 p) := by
      rw [nhds_subtype, comap_comap, comap_comap, hk.isInducing.nhds_eq_comap p,
        comap_comap]
      rfl
    have hmap : map ks (comap (Subtype.val : S → A) (𝓝 p)) =
        comap (Subtype.val : SB → B) (𝓝 (⟨k p, hp⟩ : B)) := by
      rw [← hfilter, map_comap_of_surjective hsurj]
    rw [← hmap, tendsto_map'_iff]
    have hfun : g' ∘ ks = g := funext hgg
    rw [hfun]
  -- Embedding the values and restricting their codomain preserves both limit directions.
  have G7 {A Y P : Type} [TopologicalSpace A] [TopologicalSpace Y]
      [TopologicalSpace P] (k : A → Y) (hk : IsEmbedding k)
      (S : Set P) (p₀ : P) (q : S → A) (p : A) (B : Set Y)
      (hp : k p ∈ B) (hq : ∀ a, k (q a) ∈ B) :
      Tendsto q (comap (Subtype.val : S → P) (𝓝 p₀)) (𝓝 p) ↔
        Tendsto (fun a => (⟨k (q a), hq a⟩ : B))
          (comap (Subtype.val : S → P) (𝓝 p₀)) (𝓝 (⟨k p, hp⟩ : B)) := by
    rw [tendsto_subtype_rng]
    exact hk.tendsto_nhds_iff
  -- Composition gives the inverse formula and verifies both inverse identities.
  have G8 {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y]
      [TopologicalSpace Z] (j : A ≃ₜ Y) (e : A ≃ₜ Z) :
      let E := j.symm.trans e
      (∀ y : Z, E.symm y = j (e.symm y)) ∧
      (∀ y : Z, E (j (e.symm y)) = y) ∧
      (∀ u : Y, j (e.symm (E u)) = u) := by
    dsimp
    exact ⟨fun _ => rfl, fun _ => by simp, fun _ => by simp⟩
  -- Convergence to infinity is equivalent to eventual escape from every compact set.
  have G9 {P : Type} (l : Filter P) (h : P → OnePoint ℂ) :
      Tendsto h l (𝓝 OnePoint.infty) ↔
        ∀ C : Set ℂ, IsCompact C →
          ∀ᶠ a in l, h a ∈ ((↑) : ℂ → OnePoint ℂ) '' Cᶜ ∪ {OnePoint.infty} := by
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    exact ⟨fun H C hC => H C ⟨hC.isClosed, hC⟩, fun H C hC => H C hC.2⟩
  -- C1: both inverse computations and equality only inside the open disc.
  have C1f (z : T) : (E (j z) : ℂ) = f z := by
    simpa [E] using (he z).symm
  have C1i := G8 j e
  have C1a (y : Δ) : (((E.symm y : D) : K) : OnePoint ℂ) =
      ((e.symm y : ℂ) : OnePoint ℂ) := domainHomeomorph_coordinates.1 (e.symm y)
  have C1d (y : ℂ) (hy : y ∈ Δ) :
      ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ) =
        ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ) := by
    rw [RiemannBoundary.discHomeomorphInverse_of_mem E hy,
      RiemannBoundary.discHomeomorphInverse_of_mem e hy]
    exact C1a ⟨y, hy⟩
  have C1ev (ζ : ℂ) :
      (fun y => ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ))
        =ᶠ[𝓝[Δ] ζ]
      (fun y => ((RiemannBoundary.discHomeomorphInverse e y : ℂ) : OnePoint ℂ)) :=
    Filter.Eventually.mono self_mem_nhdsWithin (fun y hy => C1d y hy)
  -- C2: metric/open source witness and its exact finite-image neighborhood.
  have C2w (p ζ : ℂ) (hp : (p : OnePoint ℂ) ∈ K)
      (h : Tendsto f (𝓝[T] p) (𝓝 ζ)) (τ : ℝ) (hτ : 0 < τ) :
      ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
        (∀ z ∈ T, z ∈ U → ‖f z - ζ‖ < τ) ∧
        ((Subtype.val : K → OnePoint ℂ) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' U)
          ∈ 𝓝 (⟨(p : OnePoint ℂ), hp⟩ : K)) ∧
        ∀ u : D, (((u : K) : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' U) →
          ‖(E u : ℂ) - ζ‖ < τ := by
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp
      (h (Metric.ball_mem_nhds ζ hτ))
    let U := Metric.ball p r
    have hb' (z : ℂ) (hz : z ∈ T) (hzU : z ∈ U) : ‖f z - ζ‖ < τ := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hb ⟨hzU, hz⟩
    have hU : IsOpen U := Metric.isOpen_ball
    refine ⟨U, hU, Metric.mem_ball_self hr, hb', ?_, ?_⟩
    · exact ((OnePoint.isOpenEmbedding_coe.isOpenMap U hU).preimage
        continuous_subtype_val).mem_nhds ⟨p, Metric.mem_ball_self hr, rfl⟩
    · intro u hu
      obtain ⟨z, hzU, hzu⟩ := hu
      have hz : z = (j.symm u : ℂ) := OnePoint.coe_injective
        (hzu.trans (domainHomeomorph_coordinates.2.1 u).symm)
      have hu' : (E u : ℂ) = f (j.symm u) := by
        simpa using C1f (j.symm u)
      rw [hu']
      exact hb' _ (j.symm u).property (hz ▸ hzU)
  -- C3: ambient composition, eventual equality, and both subspace directions.
  have C3 (p ζ : ℂ) (hp : (p : OnePoint ℂ) ∈ K)
      (h : Tendsto (RiemannBoundary.discHomeomorphInverse e) (𝓝[Δ] ζ) (𝓝 p)) :
      Tendsto (RiemannBoundary.discHomeomorphInverse E) (𝓝[Δ] ζ)
        (𝓝 (⟨(p : OnePoint ℂ), hp⟩ : K)) := by
    apply tendsto_subtype_rng.mpr
    exact (OnePoint.continuous_coe.continuousAt.tendsto.comp h).congr' (C1ev ζ).symm
  have C3w (p ζ : ℂ) (hp : (p : OnePoint ℂ) ∈ K)
      (h : Tendsto (RiemannBoundary.discHomeomorphInverse e) (𝓝[Δ] ζ) (𝓝 p))
      (V : Set K) (hV : V ∈ 𝓝 (⟨(p : OnePoint ℂ), hp⟩ : K)) :
      ∃ O : Set (OnePoint ℂ), IsOpen O ∧ (p : OnePoint ℂ) ∈ O ∧
        (Subtype.val : K → OnePoint ℂ) ⁻¹' O ⊆ V ∧
        IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' O) ∧
        ∃ ν > 0, ∀ y ∈ Δ, ‖y - ζ‖ < ν →
          RiemannBoundary.discHomeomorphInverse E y ∈ V := by
    obtain ⟨O, hO, hpO, hOV⟩ := (G2n K ⟨_, hp⟩ V).mp hV
    have hpre : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' O) :=
      hO.preimage OnePoint.continuous_coe
    obtain ⟨ν, hν, hb⟩ := Metric.mem_nhdsWithin_iff.mp (h (hpre.mem_nhds hpO))
    refine ⟨O, hO, hpO, hOV, hpre, ν, hν, ?_⟩
    intro y hy hd
    apply hOV
    change ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ) ∈ O
    rw [C1d y hy]
    exact hb ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hd, hy⟩
  -- G9/C4/C5: literal compact-complement basis memberships.
  let N (C : Set ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Cᶜ ∪ {OnePoint.infty}
  let xInf : K := ⟨OnePoint.infty, closure_geometry.2.1⟩
  have NC (C : Set ℂ) (hC : IsCompact C) : N C ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
    OnePoint.hasBasis_nhds_infty.mem_iff.mpr ⟨C, ⟨hC.isClosed, hC⟩, subset_rfl⟩
  have C4w (ζ : ℂ)
      (h : ∀ τ > 0, ∃ C : Set ℂ, IsCompact C ∧ ∀ z ∈ T, z ∉ C → ‖f z - ζ‖ < τ)
      (τ : ℝ) (hτ : 0 < τ) :
      ∃ C : Set ℂ, IsCompact C ∧
        (Subtype.val : K → OnePoint ℂ) ⁻¹' N C ∈ 𝓝 xInf ∧
        ∀ u : D, ((u : K) : OnePoint ℂ) ∈ N C → ‖(E u : ℂ) - ζ‖ < τ := by
    obtain ⟨C, hC, hb⟩ := h τ hτ
    refine ⟨C, hC, ?_, ?_⟩
    · rw [nhds_subtype]
      exact preimage_mem_comap (NC C hC)
    · intro u hu
      have hcoord := domainHomeomorph_coordinates.2.1 u
      have hzC : (j.symm u : ℂ) ∉ C := by
        change _ ∈ ((↑) : ℂ → OnePoint ℂ) '' Cᶜ ∪ {OnePoint.infty} at hu
        rw [← hcoord] at hu
        simpa only [mem_union, OnePoint.coe_injective.mem_set_image, mem_singleton_iff,
          OnePoint.coe_ne_infty, or_false, mem_compl_iff, j] using hu
      have hu' : (E u : ℂ) = f (j.symm u) := by simpa using C1f (j.symm u)
      rw [hu']
      exact hb _ (j.symm u).property hzC
  have C5w (ζ : ℂ)
      (h : ∀ C : Set ℂ, IsCompact C → ∃ ν > 0,
        ∀ y : Δ, ‖(y : ℂ) - ζ‖ < ν → (e.symm y : ℂ) ∉ C)
      (V : Set K) (hV : V ∈ 𝓝 xInf) :
      ∃ O : Set (OnePoint ℂ), IsOpen O ∧ OnePoint.infty ∈ O ∧
        (Subtype.val : K → OnePoint ℂ) ⁻¹' O ⊆ V ∧
        ∃ C : Set ℂ, IsCompact C ∧ N C ⊆ O ∧ ∃ ν > 0,
          ∀ y ∈ Δ, ‖y - ζ‖ < ν →
            ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ) ∈ N C ∧
            RiemannBoundary.discHomeomorphInverse E y ∈ V := by
    obtain ⟨O, hO, hiO, hOV⟩ := (G2n K xInf V).mp hV
    obtain ⟨C, hC, hCO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hO.mem_nhds hiO)
    obtain ⟨ν, hν, hb⟩ := h C hC.2
    refine ⟨O, hO, hiO, hOV, C, hC.2, hCO, ν, hν, ?_⟩
    intro y hy hd
    have hmem : ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ) ∈ N C := by
      rw [C1d y hy, RiemannBoundary.discHomeomorphInverse_of_mem e hy]
      exact Or.inl ⟨(e.symm ⟨y, hy⟩ : ℂ), hb ⟨y, hy⟩ hd, rfl⟩
    exact ⟨hmem, hOV (hCO hmem)⟩
  -- The exact output types are obtained by the existing neighborhood tests.
  have C2 (p ζ : ℂ) (hp : (p : OnePoint ℂ) ∈ K)
      (h : Tendsto f (𝓝[T] p) (𝓝 ζ)) :
      Tendsto (fun u : D => (E u : ℂ))
        (comap (Subtype.val : D → K) (𝓝 (⟨(p : OnePoint ℂ), hp⟩ : K))) (𝓝 ζ) := by
    apply Metric.tendsto_nhds.mpr
    intro τ hτ
    obtain ⟨U, _, _, _, hUn, hb⟩ := C2w p ζ hp h τ hτ
    apply mem_comap.mpr
    refine ⟨(Subtype.val : K → OnePoint ℂ) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' U), hUn, ?_⟩
    intro u hu
    simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hb u hu
  have C4 (ζ : ℂ)
      (h : ∀ τ > 0, ∃ C : Set ℂ, IsCompact C ∧ ∀ z ∈ T, z ∉ C → ‖f z - ζ‖ < τ) :
      Tendsto (fun u : D => (E u : ℂ))
        (comap (Subtype.val : D → K) (𝓝 xInf)) (𝓝 ζ) := by
    apply Metric.tendsto_nhds.mpr
    intro τ hτ
    obtain ⟨C, _, hCn, hb⟩ := C4w ζ h τ hτ
    apply mem_comap.mpr
    refine ⟨(Subtype.val : K → OnePoint ℂ) ⁻¹' N C, hCn, ?_⟩
    intro u hu
    simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hb u hu
  have C5 (ζ : ℂ)
      (h : ∀ C : Set ℂ, IsCompact C → ∃ ν > 0,
        ∀ y : Δ, ‖(y : ℂ) - ζ‖ < ν → (e.symm y : ℂ) ∉ C) :
      Tendsto (RiemannBoundary.discHomeomorphInverse E) (𝓝[Δ] ζ) (𝓝 xInf) := by
    apply Filter.tendsto_def.mpr
    intro V hV
    obtain ⟨O, _, _, _, C, _, _, ν, hν, hb⟩ := C5w ζ h V hV
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨ν, hν, ?_⟩
    rintro y ⟨hyb, hy⟩
    exact (hb y hy (by simpa only [Metric.mem_ball, dist_eq_norm] using hyb)).2
  have C5iff (ζ : ℂ) :
      Tendsto (RiemannBoundary.discHomeomorphInverse E) (𝓝[Δ] ζ) (𝓝 xInf) ↔
        Tendsto (fun y => ((RiemannBoundary.discHomeomorphInverse E y : K) : OnePoint ℂ))
          (𝓝[Δ] ζ) (𝓝 OnePoint.infty) := G4 K xInf _ _
  -- The textbook's six cases consume the preceding finite and ideal transports.
  -- Literal common constants, both corner coordinates, and actual triangle types.
  have ha : W4W1.NativeCornerThree.stripLeft = -1 - Real.sqrt 2 / 2 := by
    unfold W4W1.NativeCornerThree.stripLeft W4W1.NativeCornerThree.width
    ring
  have hv : -((1 + Real.sqrt 2) + 1) / 2 = W4W1.NativeCornerThree.stripLeft := by
    rw [ha]; ring
  have hcirc : -(2 + Real.sqrt 2) / 2 = W4W1.NativeCornerThree.stripLeft := by
    rw [ha]; ring
  have hquartic : W4W1.NativeCornerFour.corner =
      Complex.mk W4W1.NativeCornerThree.stripLeft (Real.sqrt 2 / 2) := rfl
  have hcubic : W4W1.NativeCornerThree.corner = Complex.mk (-1 / 2) (Real.sqrt 3 / 2) := rfl
  intro x hx
  obtain ⟨i, hi⟩ := boundary_classification.2.2.2.2.2.2.1 x |>.mp hx
  -- A finite join uses one extracted unit value and both limits from that receipt.
  have finiteJoin (p : ℂ) (hpx : (p : OnePoint ℂ) = (x : OnePoint ℂ))
      (hpair : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto f (𝓝[T] p) (𝓝 ζ) ∧
        Tendsto (RiemannBoundary.discHomeomorphInverse e) (𝓝[Δ] ζ) (𝓝 p)) :
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        Tendsto (fun u : D => ((domainHomeomorph.symm.trans e) u : ℂ))
          (comap (Subtype.val : D → K) (𝓝 x)) (𝓝 ζ) ∧
        Tendsto (RiemannBoundary.discHomeomorphInverse (domainHomeomorph.symm.trans e))
          (𝓝[Δ] ζ) (𝓝 x) := by
    have hp : (p : OnePoint ℂ) ∈ K := hpx.symm ▸ x.property
    have hxp : (⟨(p : OnePoint ℂ), hp⟩ : K) = x := Subtype.ext hpx
    obtain ⟨ζ, hu, hforward, hinverse⟩ := hpair
    exact ⟨ζ, hu, hxp ▸ C2 p ζ hp hforward, hxp ▸ C3 p ζ hp hinverse⟩
  fin_cases i
  · change (x : OnePoint ℂ) = OnePoint.infty at hi
    have hxi : x = (⟨OnePoint.infty, closure_geometry.2.1⟩ : K) := Subtype.ext hi
    obtain ⟨ζ, hu, hambForward, hambInverse, hescapeForward, hescapeInverse⟩ :=
      W4W1.NativeIdealCusp.exists_boundary_limits e f he hf
    exact ⟨ζ, hu, hxi.symm ▸ C4 ζ hescapeForward, hxi.symm ▸ C5 ζ hescapeInverse⟩
  · change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ''
      {p : ℂ | p.re = W4W1.NativeCornerThree.stripLeft ∧ 0 < p.im ∧ 1 < ‖p + 1‖} at hi
    obtain ⟨p, hp, hpx⟩ := hi
    exact finiteJoin p hpx (W4W1.NativeStraightSides.exists_left_boundary_limits p
      hp.1 hp.2.1 hp.2.2 e f he hf)
  · change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ''
      {p : ℂ | p.re = -1 / 2 ∧ 0 < p.im ∧ 1 < ‖p + 1‖} at hi
    obtain ⟨p, hp, hpx⟩ := hi
    exact finiteJoin p hpx (W4W1.NativeStraightSides.exists_right_boundary_limits p
      hp.1 hp.2.1 hp.2.2 e f he hf)
  · change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ''
      {p : ℂ | W4W1.NativeCornerThree.stripLeft < p.re ∧ p.re < -1 / 2 ∧
        0 < p.im ∧ ‖p + 1‖ = 1} at hi
    obtain ⟨p, hp, hpx⟩ := hi
    exact finiteJoin p hpx (W4W1.NativeCircleSide.exists_boundary_limits p
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 e f he hf)
  · change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ''
      {p : ℂ | p = Complex.mk W4W1.NativeCornerThree.stripLeft (Real.sqrt 2 / 2)} at hi
    obtain ⟨p, hp, hpx⟩ := hi
    change p = W4W1.NativeCornerFour.corner at hp
    subst p
    exact finiteJoin _ hpx (W4W1.NativeCornerFour.exists_boundary_limits e f he hf)
  · change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) ''
      {p : ℂ | p = W4W1.NativeCornerThree.corner} at hi
    obtain ⟨p, hp, hpx⟩ := hi
    change p = W4W1.NativeCornerThree.corner at hp
    subst p
    exact finiteJoin _ hpx (W4W1.NativeCornerThree.exists_boundary_limits e f he hf)

end W4W1.NativeBoundaryLimits
