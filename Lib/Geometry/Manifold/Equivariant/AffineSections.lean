/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Equivariant.AffineSections
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth equivariant affine sections

For a smooth proper action of a discrete group on a finite-dimensional Hausdorff second-countable
manifold whose orbit space is Hausdorff and paracompact, invariant smooth partitions of unity
subordinate to the saturations of an open family exist: bump functions on relatively compact
precise slices are averaged over the finite stabilizers, extended to the saturations by
translates (a locally finite family by properness) and normalized.  With them the locally
constant local sections on slices glue to a smooth equivariant affine section.  No smooth
structure on the orbit space is assumed.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace EquivariantAffine

open scoped BigOperators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [Group G]
variable {U : Type w} [TopologicalSpace U] [MulAction G U]

/-- Saturations are invariant. -/
private theorem smul_mem_saturation {V : Set U} (g : G) {z : U} (hz : z ∈ saturation (G := G) V) :
    g • z ∈ saturation (G := G) V := by
  obtain ⟨g', y, hy, rfl⟩ := hz
  exact ⟨g * g', y, hy, mul_smul _ _ _⟩

/-- Saturations of open sets are open. -/
theorem isOpen_saturation [ContinuousConstSMul G U] {V : Set U} (hV : IsOpen V) :
    IsOpen (saturation (G := G) V) := by
  have : saturation (G := G) V = ⋃ g : G, (fun y => g • y) '' V := by
    ext z
    simp only [saturation, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
  rw [this]
  exact isOpen_iUnion fun g => isOpenMap_smul g V hV

/-- The translates of a compact set under a proper action form a locally finite family. -/
theorem locallyFinite_translates [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G U]
    [ProperSMul G U] [WeaklyLocallyCompactSpace U] {T : Set U} (hT : IsCompact T) :
    LocallyFinite fun g : G => (fun y => g • y) '' T := by
  intro z
  obtain ⟨L, hL, hLz⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds z
  refine ⟨L, hLz, ?_⟩
  have hfin := (ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) (hT.union hL)
    (hT.union hL)).finite_of_discrete
  apply hfin.subset
  rintro g ⟨_, ⟨y, hy, rfl⟩, hyL⟩
  exact ⟨g • y, Set.smul_mem_smul_set (Or.inl hy), Or.inr hyL⟩

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
variable [IsManifold I ∞ U] [T2Space U] [SecondCountableTopology U]
variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G U] [ProperSMul G U]
variable [T2Space (MulAction.orbitRel.Quotient G U)] [ParacompactSpace (MulAction.orbitRel.Quotient G U)]

/-- On a precise slice with finite stabilizer, a smooth bump which is one near a compact set
`C` and supported in a compact `L` inside the slice, averaged over the stabilizer and extended
by translates, is a smooth invariant nonnegative function supported in the saturation of `L`
and positive on `C`. -/
theorem invariant_bump (hG : ∀ g : G, ContMDiff I I ∞ (fun x : U => g • x)) (x : U)
    [Finite (MulAction.stabilizer G x)] (P : Set U) (hPo : IsOpen P)
    (hPstab : ∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' P = P)
    (hPdis : ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' P) P)
    (C L : Set U) (hC : IsCompact C) (hL : IsCompact L) (hCL : C ⊆ interior L) (hLP : L ⊆ P) :
    ∃ b : U → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ z, 0 ≤ b z) ∧ (∀ (g : G) z, b (g • z) = b z) ∧
      tsupport b ⊆ saturation (G := G) L ∧ ∀ z ∈ C, 0 < b z := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  haveI := Fintype.ofFinite (MulAction.stabilizer G x)
  obtain ⟨β, hβ1, hβ0, hβr⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hC.isClosed hCL
  let βbar : U → ℝ := fun y => ∑ h : MulAction.stabilizer G x, β ((h : G) • y)
  have hβbar_smooth : ContMDiff I 𝓘(ℝ) ∞ βbar :=
    contMDiff_finsetSum fun h _ => β.contMDiff.comp (hG h)
  have hβbar_nonneg : ∀ y, 0 ≤ βbar y := fun y => Finset.sum_nonneg fun h _ => (hβr _).1
  have hβbar_inv : ∀ (k : MulAction.stabilizer G x) y, βbar ((k : G) • y) = βbar y := by
    intro k y
    simp only [βbar, ← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun h => rfl)
  let T : Set U := ⋃ h : MulAction.stabilizer G x, (fun y => ((h : G))⁻¹ • y) '' L
  have hTc : IsCompact T := isCompact_iUnion fun h => hL.image (continuous_const_smul _)
  have hTP : T ⊆ P := by
    intro y hy
    obtain ⟨h, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    have := hPstab h⁻¹
    rw [← this]
    exact ⟨z, hLP hz, rfl⟩
  have hβbarT : ∀ y, βbar y ≠ 0 → y ∈ T := by
    intro y hy
    by_contra hyT
    apply hy
    apply Finset.sum_eq_zero
    intro h _
    apply hβ0
    intro hhy
    apply hyT
    exact Set.mem_iUnion.mpr ⟨h, (h : G) • y, hhy, inv_smul_smul _ _⟩
  let b : U → ℝ := fun z => if hz : ∃ g : G, g⁻¹ • z ∈ P then βbar (hz.choose⁻¹ • z) else 0
  have hb : ∀ (g : G) z, g⁻¹ • z ∈ P → b z = βbar (g⁻¹ • z) := by
    intro g z hgz
    have hz : ∃ g : G, g⁻¹ • z ∈ P := ⟨g, hgz⟩
    simp only [b, dif_pos hz]
    have h₁ : hz.choose⁻¹ • z ∈ P := hz.choose_spec
    have hk : g⁻¹ * hz.choose ∈ MulAction.stabilizer G x := by
      by_contra hn
      apply Set.disjoint_left.mp (hPdis _ hn) ⟨hz.choose⁻¹ • z, h₁, ?_⟩ hgz
      change (g⁻¹ * hz.choose) • (hz.choose⁻¹ • z) = g⁻¹ • z
      rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
    have := hβbar_inv ⟨_, hk⟩ (hz.choose⁻¹ • z)
    simp only [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at this
    exact this.symm
  have hb0 : ∀ z, ¬ (∃ g : G, g⁻¹ • z ∈ P) → b z = 0 := fun z hz => dif_neg hz
  have hbsupp : ∀ z, b z ≠ 0 → ∃ g : G, ∃ y ∈ T, z = g • y := by
    intro z hz
    by_cases h : ∃ g : G, g⁻¹ • z ∈ P
    · obtain ⟨g, hg⟩ := h
      rw [hb g z hg] at hz
      exact ⟨g, _, hβbarT _ hz, (smul_inv_smul g z).symm⟩
    · exact absurd (hb0 z h) hz
  -- the translates of `T` form a locally finite family of closed sets
  have hGT : IsClosed (⋃ g : G, (fun y => g • y) '' T) :=
    (locallyFinite_translates hTc).isClosed_iUnion fun g =>
      (hTc.image (continuous_const_smul g)).isClosed
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases h : ∃ g : G, g⁻¹ • z ∈ P
    · obtain ⟨g, hg⟩ := h
      have hopen : IsOpen ((fun w => g⁻¹ • w) ⁻¹' P) := hPo.preimage (continuous_const_smul _)
      apply ((hβbar_smooth.comp (hG g⁻¹)) z).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hg] with w hw
      exact hb g w hw
    · have hz : z ∉ ⋃ g : G, (fun y => g • y) '' T := by
        intro hz
        obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
        exact h ⟨g, by rw [inv_smul_smul]; exact hTP hy⟩
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hGT.isOpen_compl.mem_nhds hz] with w hw
      by_contra hne
      obtain ⟨g, y, hy, rfl⟩ := hbsupp w hne
      exact hw (Set.mem_iUnion.mpr ⟨g, y, hy, rfl⟩)
  · intro z
    by_cases h : ∃ g : G, g⁻¹ • z ∈ P
    · obtain ⟨g, hg⟩ := h
      rw [hb g z hg]
      exact hβbar_nonneg _
    · rw [hb0 z h]
  · intro g z
    by_cases h : ∃ g' : G, g'⁻¹ • z ∈ P
    · obtain ⟨g', hg'⟩ := h
      have h2 : (g * g')⁻¹ • (g • z) = g'⁻¹ • z := by
        rw [mul_inv_rev, mul_smul, inv_smul_smul]
      rw [hb (g * g') (g • z) (h2 ▸ hg'), h2, hb g' z hg']
    · have h2 : ¬ ∃ g'' : G, g''⁻¹ • (g • z) ∈ P := by
        rintro ⟨g'', hg''⟩
        exact h ⟨g⁻¹ * g'', by rwa [mul_inv_rev, inv_inv, mul_smul]⟩
      rw [hb0 z h, hb0 _ h2]
  · apply closure_minimal _ hGT |>.trans
    · rintro _ hz
      obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨h, w, hw, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨g * ((h : G))⁻¹, w, hw, by rw [mul_smul]⟩
    · intro z hz
      obtain ⟨g, y, hy, rfl⟩ := hbsupp z hz
      exact Set.mem_iUnion.mpr ⟨g, y, hy, rfl⟩
  · intro z hz
    have hzP : z ∈ P := hLP (interior_subset (hCL hz))
    rw [hb 1 z (by rwa [inv_one, one_smul])]
    simp only [inv_one, one_smul]
    have h1 : β z = 1 := hβ1.self_of_nhdsSet z hz
    calc (0 : ℝ) < β z := by rw [h1]; exact one_pos
      _ = β (((1 : MulAction.stabilizer G x) : G) • z) := by simp
      _ ≤ βbar z := Finset.single_le_sum (f := fun h : MulAction.stabilizer G x =>
          β ((h : G) • z)) (fun h _ => (hβr _).1) (Finset.mem_univ 1)

/-- An invariant smooth partition of unity subordinate to the saturations of an open family whose
saturations cover. -/
theorem invariant_partition (hG : ∀ g : G, ContMDiff I I ∞ (fun x : U => g • x))
    {ι : Type*} (V : ι → Set U) (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x, ∃ i, x ∈ saturation (G := G) (V i)) :
    ∃ ρ : SmoothPartitionOfUnity ι I U Set.univ,
      ρ.IsSubordinate (fun i => saturation (G := G) (V i)) ∧
      ∀ i (g : G) x, ρ i (g • x) = ρ i x := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  let π : U → MulAction.orbitRel.Quotient G U := Quotient.mk (MulAction.orbitRel G U)
  have hπq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := U)
  have hπg : ∀ (g : G) u, π (g • u) = π u := fun g u =>
    Quotient.sound (s := MulAction.orbitRel G U) ⟨g, rfl⟩
  choose idx hidx using hcover
  have hS : ∀ u, saturation (G := G) (V (idx u)) ∈ 𝓝 u :=
    fun u => (isOpen_saturation (hV _)).mem_nhds (hidx u)
  choose hfin P hPo huP hPS hPc hPstab hPdis using fun u => proper_slices (G := G) u _ (hS u)
  choose W hWn hWc hWP using fun u => exists_mem_nhds_isClosed_subset ((hPo u).mem_nhds (huP u))
  choose hfin' P' hP'o huP' hP'W hP'c hP'stab hP'dis using
    fun u => proper_slices (G := G) u (W u) (hWn u)
  obtain ⟨O, hOo, hOcov, hOlf, hOsub⟩ := precise_refinement (fun u => π '' P' u)
    (fun u => hπq.isOpenMap _ (hP'o u)) (by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨u, rfl⟩ := hπq.surjective q
      exact Set.mem_iUnion.mpr ⟨u, u, huP' u, rfl⟩)
  obtain ⟨Fs, hFcov, hFc, hFO⟩ :=
    exists_iUnion_eq_closed_subset hOo (fun q => hOlf.point_finite q) hOcov
  have hCcomp : ∀ u, IsCompact (π ⁻¹' Fs u ∩ closure (P' u)) :=
    fun u => (hP'c u).inter_left ((hFc u).preimage hπq.continuous)
  have hCD : ∀ u, π ⁻¹' Fs u ∩ closure (P' u) ⊆ π ⁻¹' O u ∩ P u := fun u y hy =>
    ⟨hFO u hy.1, ((closure_minimal (hP'W u) (hWc u)).trans (hWP u)) hy.2⟩
  have hDo : ∀ u, IsOpen (π ⁻¹' O u ∩ P u) :=
    fun u => ((hOo u).preimage hπq.continuous).inter (hPo u)
  choose L hLc hCL hLD using fun u => exists_compact_between (hCcomp u) (hDo u) (hCD u)
  have hbump : ∀ u, ∃ b : U → ℝ, ContMDiff I 𝓘(ℝ) ∞ b ∧ (∀ z, 0 ≤ b z) ∧
      (∀ (g : G) z, b (g • z) = b z) ∧ tsupport b ⊆ saturation (G := G) (L u) ∧
      ∀ z ∈ π ⁻¹' Fs u ∩ closure (P' u), 0 < b z := fun u => by
    haveI := hfin u
    exact invariant_bump I hG u (P u) (hPo u) (hPstab u) (hPdis u) _ _ (hCcomp u) (hLc u)
      (hCL u) (fun y hy => (hLD u hy).2)
  choose b hbs hbn hbi hbt hbp using hbump
  have hbO : ∀ u, Function.support (b u) ⊆ π ⁻¹' O u := fun u z hz => by
    obtain ⟨g, y, hyL, rfl⟩ := hbt u (subset_tsupport _ hz)
    have := (hLD u hyL).1
    simpa [Set.mem_preimage, hπg] using this
  have hbS : ∀ u, tsupport (b u) ⊆ saturation (G := G) (V (idx u)) := fun u z hz => by
    obtain ⟨g, y, hyL, rfl⟩ := hbt u hz
    exact smul_mem_saturation g (hPS u (hLD u hyL).2)
  have hbpos : ∀ z, ∃ u, 0 < b u z := fun z => by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hFcov ▸ Set.mem_univ (π z))
    obtain ⟨y, hyP', hyz⟩ := hOsub u (hFO u hu)
    obtain ⟨g, hg⟩ := Quotient.exact (s := MulAction.orbitRel G U) hyz
    have hyC : y ∈ π ⁻¹' Fs u ∩ closure (P' u) :=
      ⟨by rw [Set.mem_preimage, hyz]; exact hu, subset_closure hyP'⟩
    refine ⟨u, ?_⟩
    change g • z = y at hg
    rw [← hbi u g z, hg]
    exact hbp u y hyC
  have hlf : LocallyFinite fun u => Function.support (b u) :=
    (hOlf.preimage_continuous hπq.continuous).subset hbO
  -- regroup by the index
  let bi : ι → U → U → ℝ := fun i u => if idx u = i then b u else 0
  have hbi_supp : ∀ i u, Function.support (bi i u) ⊆ Function.support (b u) := by
    intro i u z hz
    by_cases h : idx u = i
    · simpa [bi, h] using hz
    · simp [bi, h] at hz
  let B : ι → U → ℝ := fun i z => ∑ᶠ u, bi i u z
  have hBs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (B i) := fun i =>
    contMDiff_finsum (fun u => by
      by_cases h : idx u = i
      · simpa [bi, h] using hbs u
      · simp only [bi, h, if_false]
        exact contMDiff_const)
      (hlf.subset (hbi_supp i))
  have hBsupp : ∀ i, Function.support (B i) ⊆ ⋃ u : {u // idx u = i}, Function.support (b u) := by
    intro i z hz
    obtain ⟨u, hu⟩ : ∃ u, bi i u z ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hz (finsum_eq_zero_of_forall_eq_zero hall)
    have hidxu : idx u = i := by
      by_contra h
      simp [bi, h] at hu
    exact Set.mem_iUnion.mpr ⟨⟨u, hidxu⟩, by simpa [bi, hidxu] using hu⟩
  have hBlf : LocallyFinite fun i => Function.support (B i) := by
    intro z
    obtain ⟨N, hN, hfinN⟩ := hlf z
    refine ⟨N, hN, (hfinN.image idx).subset ?_⟩
    rintro i ⟨w, hwB, hwN⟩
    obtain ⟨⟨u, hu⟩, hwu⟩ := Set.mem_iUnion.mp (hBsupp i hwB)
    exact ⟨u, ⟨w, hwu, hwN⟩, hu⟩
  have hBn : ∀ i z, 0 ≤ B i z := fun i z => finsum_nonneg fun u => by
    by_cases h : idx u = i
    · simp only [bi, h, if_true]; exact hbn u z
    · simp [bi, h]
  have hBi : ∀ i (g : G) z, B i (g • z) = B i z := fun i g z => by
    simp only [B, bi]
    congr 1
    funext u
    split_ifs <;> simp [hbi]
  let Tt : U → ℝ := fun z => ∑ᶠ i, B i z
  have hTs : ContMDiff I 𝓘(ℝ) ∞ Tt := contMDiff_finsum hBs hBlf
  have hTpos : ∀ z, 0 < Tt z := by
    intro z
    obtain ⟨u, hu⟩ := hbpos z
    have h1 : b u z ≤ B (idx u) z := by
      have := single_le_finsum (f := fun u' => bi (idx u) u' z) u
        ((hlf.point_finite z).subset fun u' hu' => hbi_supp (idx u) u' hu')
        (fun u' => by
          by_cases h : idx u' = idx u
          · simp only [bi, h, if_true]; exact hbn u' z
          · simp [bi, h])
      simpa [bi] using this
    have h2 : B (idx u) z ≤ Tt z :=
      single_le_finsum (f := fun i => B i z) (idx u) (hBlf.point_finite z) (fun i => hBn i z)
    linarith
  have hTi : ∀ (g : G) z, Tt (g • z) = Tt z := fun g z => by
    simp only [Tt, hBi]
  let ρ : SmoothPartitionOfUnity ι I U Set.univ :=
    { toFun := fun i => ⟨fun z => B i z / Tt z, (hBs i).div₀ hTs fun z => (hTpos z).ne'⟩
      locallyFinite' := hBlf.subset fun i z hz => by
        simp only [Function.mem_support, ContMDiffMap.coeFn_mk, ne_eq] at hz ⊢
        intro h0
        exact hz (by rw [h0, zero_div])
      nonneg' := fun i z => div_nonneg (hBn i z) (hTpos z).le
      sum_eq_one' := fun z _ => by
        simp only [ContMDiffMap.coeFn_mk]
        simp_rw [div_eq_mul_inv]
        rw [← finsum_mul]
        exact mul_inv_cancel₀ (hTpos z).ne'
      sum_le_one' := fun z => by
        simp only [ContMDiffMap.coeFn_mk]
        simp_rw [div_eq_mul_inv]
        rw [← finsum_mul, mul_inv_cancel₀ (hTpos z).ne'] }
  refine ⟨ρ, fun i => ?_, fun i g z => ?_⟩
  · have hsub : tsupport (ρ i) ⊆ tsupport (B i) := by
      apply closure_mono
      intro z hz
      simp only [Function.mem_support] at hz ⊢
      intro h0
      exact hz (by change B i z / Tt z = 0; rw [h0, zero_div])
    have hlf' : LocallyFinite fun u : {u // idx u = i} => tsupport (b u) :=
      (hlf.comp_injective Subtype.val_injective).closure
    have hZc : IsClosed (⋃ u : {u // idx u = i}, tsupport (b u)) :=
      hlf'.isClosed_iUnion fun _ => isClosed_tsupport _
    have hZ : (⋃ u : {u // idx u = i}, tsupport (b u)) ⊆ saturation (G := G) (V i) :=
      Set.iUnion_subset fun u => by
        have := hbS u.1
        rwa [u.2] at this
    exact hsub.trans ((closure_minimal ((hBsupp i).trans
      (Set.iUnion_mono fun u => subset_tsupport _)) hZc).trans hZ)
  · change B i (g • z) / Tt (g • z) = B i z / Tt z
    rw [hBi, hTi]

/-- A smooth proper action of a discrete group with Hausdorff paracompact orbit space carries a
smooth equivariant affine section `h (g x) = R_g h(x) + λ_g`. -/
theorem smooth_section (hG : ∀ g : G, ContMDiff I I ∞ (fun x : U => g • x))
    (R : G →* (E ≃L[ℝ] E)) (coc : G → E) (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∃ h : U → E, ContMDiff I (𝓘(ℝ, E)) ∞ h ∧ ∀ g x, h (g • x) = R g (h x) + coc g := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  choose hfin P hPo huP _hPU _hPc hPstab hPdis using
    fun u : U => proper_slices (G := G) u Set.univ Filter.univ_mem
  have hloc : ∀ u, ∃ h : U → E, (∀ z ∈ saturation (G := G) (P u), ContMDiffAt I (𝓘(ℝ, E)) ∞ h z) ∧
      ∀ g y, y ∈ saturation (G := G) (P u) → h (g • y) = R g (h y) + coc g := fun u => by
    haveI := Fintype.ofFinite (MulAction.stabilizer G u)
    obtain ⟨h, -, h2, h3⟩ := local_section u (P u) (hPo u) (huP u) (hPstab u) (hPdis u) R coc hcoc
    refine ⟨h, ?_, h3⟩
    rintro _ ⟨g, y, hy, rfl⟩
    have hopen : IsOpen ((fun w => g⁻¹ • w) ⁻¹' P u) := (hPo u).preimage (continuous_const_smul _)
    apply (contMDiffAt_const (c := h (g • y))).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds (by simpa using hy)] with w hw
    have hw' : w = g • (g⁻¹ • w) := (smul_inv_smul g w).symm
    rw [hw', h2 g _ hw, h2 g y hy]
  choose hl hls hle using hloc
  obtain ⟨ρ, hρ, hρi⟩ := invariant_partition I hG P hPo (fun u => ⟨u, 1, u, huP u, one_smul _ _⟩)
  refine ⟨fun z => ∑ᶠ u, ρ u z • hl u z, ρ.contMDiff_finsum_smul fun u z hz =>
    hls u z (hρ u hz), fun g z => ?_⟩
  have hterm : ∀ u, ρ u (g • z) • hl u (g • z) = ρ u z • (R g (hl u z) + coc g) := by
    intro u
    rw [hρi]
    by_cases h0 : ρ u z = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [hle u g z (hρ u (subset_tsupport _ h0))]
  simp only [hterm]
  set t := (ρ.locallyFinite.point_finite z).toFinset
  have ht : ∀ (X : U → E), Function.support (fun u => ρ u z • X u) ⊆ (t : Set U) := by
    intro X u hu
    simp only [t, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hu (by simp only [h0, zero_smul])
  have hone : ∑ u ∈ t, ρ u z = 1 := by
    rw [← finsum_eq_sum_of_support_subset (fun u => ρ u z) (by
      intro u hu
      simpa [t] using hu)]
    exact ρ.sum_eq_one (Set.mem_univ z)
  rw [finsum_eq_sum_of_support_subset _ (ht _), finsum_eq_sum_of_support_subset _ (ht _)]
  exact (affine_weighted_sum t (fun u => ρ u z) (fun u => hl u z) hone
    (R g : E →L[ℝ] E) (coc g)).symm

end Smooth

end EquivariantAffine

end
