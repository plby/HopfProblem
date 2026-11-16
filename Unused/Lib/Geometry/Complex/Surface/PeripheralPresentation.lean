/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Surface.Covering

/-!
# Unused: normal closure of the finite peripheral powers

For a simply connected Riemann surface with a holomorphic, properly discontinuous, faithful
action whose quotient is the plane with two cone points of orders `a` and `b`, the kernel of the
endpoint map of the regular cover is the normal closure of the `a`-th and `b`-th powers of the
two marked positive meridians, and the group is the free product of the cyclic groups of orders
`a` and `b` (`RiemannSurface.peripheral_normal_closure`).  Nothing uses it.

Moved here verbatim from `Lib/Geometry/Complex/Surface/Covering.lean` (its `section N46`, with all
of its private helpers), together with verbatim copies of the four private lemmas of that file
which its proofs use and which stay there: `punctured_ball_isPathConnected`,
`ball_image_simply`, `planePath` and `quotient_symm_symm'`.
-/

noncomputable section
universe u v w w' h s t
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

namespace RiemannSurface
open HolomorphicGraph PuncturedDisc

private theorem punctured_ball_isPathConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {c}) := by
  have := PuncturedPlaneCyclic.puncturedBall_pathConnectedSpace r hr
  have h := isPathConnected_range (f := fun z : PuncturedPlaneCyclic.PuncturedBall r =>
    c + ((z.1 : Metric.ball (0 : ℂ) r) : ℂ)) (by fun_prop)
  convert h using 1
  ext w
  constructor
  · rintro ⟨hw, hne⟩
    refine ⟨⟨⟨w - c, ?_⟩, sub_ne_zero.2 hne⟩, by simp⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  · rintro ⟨⟨⟨z, hz⟩, hz0⟩, rfl⟩
    refine ⟨?_, by simpa using hz0⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz

/-- The image of a round ball in the target of a chart is simply connected. -/
private theorem ball_image_simply {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X ℂ)
    (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball c r ⊆ φ.target) : IsSimplyConnected (φ.symm '' Metric.ball c r) := by
  have hemb := φ.symm.isOpenEmbedding_restrict.isEmbedding
  have himg : φ.symm '' Metric.ball c r =
      (φ.symm.source.domRestrict φ.symm) '' ((↑) ⁻¹' Metric.ball c r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg, hemb.isSimplyConnected_image]
  have hval : ((↑) : φ.symm.source → ℂ) '' ((↑) ⁻¹' Metric.ball c r) = Metric.ball c r := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 hsub
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, hval]
  have := (convex_ball c r).contractibleSpace (Metric.nonempty_ball.2 hr)
  exact SimplyConnectedSpace.ofContractible _

/-- A path of the twice-punctured plane given by a formula. -/
private def planePath {a c : TwicePuncturedPlane} (f : ℝ → ℂ) (hf : Continuous f)
    (hmem : ∀ t : unitInterval, f t ≠ 0 ∧ f t ≠ 1) (h0 : f 0 = a.1) (h1 : f 1 = c.1) :
    Path a c where
  toFun t := ⟨f t, hmem t⟩
  continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simpa using h0)
  target' := Subtype.ext (by simpa using h1)

private theorem quotient_symm_symm' {x y : TwicePuncturedPlane}
    (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

section N46
variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
variable [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [SecondCountableTopology S] [SimplyConnectedSpace S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S] [FaithfulSMul G S]

/-- Van Kampen, kernel half: a loop of `U` which is trivial in `U ∪ V` lies in the normal closure
of the loops of `U ∩ V`. -/
private theorem vanKampen_kernel {X : Type*} [TopologicalSpace X]
    (D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover X) :
    D.inclusionHomU.ker ≤ Subgroup.normalClosure (Set.range D.overlapHomU) := by
  set N := Subgroup.normalClosure (Set.range D.overlapHomU)
  let fU : D.UGroup →* D.UGroup ⧸ N := QuotientGroup.mk' N
  let fV : D.VGroup →* D.UGroup ⧸ N := 1
  have hc : D.Compatible fU fV := by
    ext g
    change (QuotientGroup.mk' N) (D.overlapHomU g) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨g, rfl⟩
  intro g hg
  have h := DFunLike.congr_fun (D.lift_comp_inclusionU fU fV hc) g
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one] at h
  exact (QuotientGroup.eq_one_iff g).1 h.symm

/-- Van Kampen, surjectivity half, when the second open set is simply connected. -/
private theorem vanKampen_surjective {X : Type*} [TopologicalSpace X]
    (D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover X) (hV : SimplyConnectedSpace D.V) :
    Function.Surjective D.inclusionHomU :=
  D.inclusionHomU_surjective_of_overlapHomV_surjective fun g =>
    ⟨1, by rw [map_one]; exact Subsingleton.elim _ _⟩

/-- The complement of the deleted points together with finitely many of them. -/
private def zSet {Y : Type*} [TopologicalSpace Y] (O : TopologicalSpace.Opens Y)
    (W : Y → TopologicalSpace.Opens Y) (F : Finset Y) : TopologicalSpace.Opens Y :=
  ⟨(O : Set Y) ∪ ⋃ f ∈ F, ⋃ (_ : f ∉ O), (W f : Set Y),
    O.isOpen.union (isOpen_biUnion fun f _ => isOpen_iUnion fun _ => (W f).isOpen)⟩

private theorem mem_zSet {Y : Type*} [TopologicalSpace Y] {O : TopologicalSpace.Opens Y}
    {W : Y → TopologicalSpace.Opens Y} (hWc : ∀ d, d ∉ O → d ∈ W d)
    (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O) {F : Finset Y} {s : Y} :
    s ∈ zSet O W F ↔ s ∈ O ∨ (s ∈ F ∧ s ∉ O) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨f, hf, h⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨hfO, h⟩ := Set.mem_iUnion.1 h
      by_cases hsf : s = f
      · subst hsf
        exact Or.inr ⟨hf, hfO⟩
      · exact Or.inl (hWO f hfO s h hsf)
  · rintro (h | ⟨hF, hO⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨s, hF, Set.mem_iUnion.2 ⟨hO, hWc s hO⟩⟩)

private theorem zSet_pathConnected {Y : Type*} [TopologicalSpace Y] {O : TopologicalSpace.Opens Y}
    [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y} (hWc : ∀ d, d ∉ O → d ∈ W d)
    (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d})) (F : Finset Y) :
    IsPathConnected (zSet O W F : Set Y) := by
  have hO : IsPathConnected (O : Set Y) := by
    rw [isPathConnected_iff_pathConnectedSpace]
    infer_instance
  obtain ⟨o, ho, hoj⟩ := hO
  refine ⟨o, Or.inl ho, fun {y} hy => ?_⟩
  rcases (mem_zSet hWc hWO).1 hy with hyO | ⟨hyF, hyO⟩
  · exact (hoj hyO).mono Set.subset_union_left
  · have hW : IsPathConnected (W y : Set Y) := by
      have := hWs y hyO
      rw [isPathConnected_iff_pathConnectedSpace]
      infer_instance
    obtain ⟨w, hw, hwy⟩ := (hWp y hyO).nonempty
    have hwO : w ∈ O := hWO y hyO w hw hwy
    have hsub : (W y : Set Y) ⊆ zSet O W F := fun v hv => (mem_zSet hWc hWO).2 (by
      by_cases hvy : v = y
      · subst hvy
        exact Or.inr ⟨hyF, hyO⟩
      · exact Or.inl (hWO y hyO v hv hvy))
    exact ((hoj hwO).mono Set.subset_union_left).trans
      ((hW.joinedIn w hw y (hWc y hyO)).mono hsub)

/-- The inclusion of the complement of the deleted points into a filling. -/
private def zIncl {Y : Type*} [TopologicalSpace Y] (O : TopologicalSpace.Opens Y)
    (W : Y → TopologicalSpace.Opens Y) (F : Finset Y) : C(O, zSet O W F) :=
  ⟨fun o => ⟨o.1, Or.inl o.2⟩, by fun_prop⟩

private theorem basepointChange_mk {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (p : Path x₀ x₁)
    (γ : Path x₀ x₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk (p.symm.trans (γ.trans p)) := rfl

/-- Filling one more deleted point: van Kampen for the filling minus that point and a disc. -/
private theorem fill_point {Y : Type*} [TopologicalSpace Y] [T2Space Y] [DecidableEq Y]
    {O : TopologicalSpace.Opens Y} [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y}
    (hWc : ∀ d, d ∉ O → d ∈ W d) (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d}))
    (x : O) (F : Finset Y) (d : Y) (hd : d ∉ O) (hdF : d ∉ F)
    (NL : Subgroup (FundamentalGroup O x)) [NL.Normal]
    (hgen : ∀ (y : O), (y : Y) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y), (∀ t, (ℓ t : Y) ∈ W d) →
      (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL)
    (IH₁ : ∀ γ, FundamentalGroup.map (zIncl O W F) x γ = 1 → γ ∈ NL)
    (IH₂ : Function.Surjective (FundamentalGroup.map (zIncl O W F) x)) :
    (∀ γ, FundamentalGroup.map (zIncl O W (insert d F)) x γ = 1 → γ ∈ NL) ∧
      Function.Surjective (FundamentalGroup.map (zIncl O W (insert d F)) x) := by
  classical
  set Z := zSet O W F
  set Z' := zSet O W (insert d F)
  have memZ : ∀ s, s ∈ Z ↔ s ∈ O ∨ (s ∈ F ∧ s ∉ O) := fun s => mem_zSet hWc hWO
  have memZ' : ∀ s, s ∈ Z' ↔ s ∈ O ∨ (s ∈ insert d F ∧ s ∉ O) := fun s => mem_zSet hWc hWO
  have hZd : ∀ s ∈ Z, s ≠ d := by
    intro s hs hsd
    subst hsd
    rcases (memZ s).1 hs with h | ⟨h, -⟩
    · exact hd h
    · exact hdF h
  let k : C(Z, Z') := ⟨fun z => ⟨z.1, (memZ' z.1).2 (by
      rcases (memZ z.1).1 z.2 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨Finset.mem_insert_of_mem h, h'⟩)⟩, by fun_prop⟩
  have hk : k.comp (zIncl O W F) = zIncl O W (insert d F) := rfl
  have hWZ' : ∀ w ∈ W d, w ∈ Z' := fun w hw => (memZ' w).2 (by
    by_cases hwd : w = d
    · subst hwd
      exact Or.inr ⟨Finset.mem_insert_self _ _, hd⟩
    · exact Or.inl (hWO d hd w hw hwd))
  obtain ⟨z₀, hz₀W, hz₀d⟩ := (hWp d hd).nonempty
  have hz₀O : z₀ ∈ O := hWO d hd z₀ hz₀W hz₀d
  let zo : O := ⟨z₀, hz₀O⟩
  let τ₀ : Path x zo := PathConnectedSpace.somePath x zo
  let U' : TopologicalSpace.Opens Z' :=
    ⟨{y | y.1 ≠ d}, isOpen_ne_fun continuous_subtype_val continuous_const⟩
  let V' : TopologicalSpace.Opens Z' := ⟨{y | y.1 ∈ W d}, (W d).isOpen.preimage continuous_subtype_val⟩
  have himU : Subtype.val '' (U' : Set Z') = (Z : Set Y) := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (memZ' y.1).1 y.2 with h | ⟨h, h'⟩
      · exact (memZ _).2 (Or.inl h)
      · rcases Finset.mem_insert.1 h with h | h
        · exact absurd h hy
        · exact (memZ _).2 (Or.inr ⟨h, h'⟩)
    · intro hs
      exact ⟨⟨s, (k ⟨s, hs⟩).2⟩, hZd s hs, rfl⟩
  have himV : Subtype.val '' (V' : Set Z') = (W d : Set Y) := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hs
      exact ⟨⟨s, hWZ' s hs⟩, hs, rfl⟩
  have himUV : Subtype.val '' ((U' : Set Z') ∩ V') = (W d : Set Y) \ {d} := by
    ext s
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2, hy1⟩
    · rintro ⟨hs, hsd⟩
      exact ⟨⟨s, hWZ' s hs⟩, ⟨hsd, hs⟩, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : Z' → Y) := Topology.IsInducing.subtypeVal
  let D : FundamentalGroup.VanKampen.Cocone.TwoOpenCover Z' :=
    { U := U'
      V := V'
      cover := by
        refine Set.eq_univ_of_forall fun y => ?_
        by_cases hy : y.1 = d
        · right
          change y.1 ∈ W d
          rw [hy]
          exact hWc d hd
        · exact Or.inl hy
      pathConnectedU := by
        rw [hind.isPathConnected_iff, himU]
        exact zSet_pathConnected hWc hWO hWs hWp F
      pathConnectedV := by
        rw [hind.isPathConnected_iff, himV, isPathConnected_iff_pathConnectedSpace]
        have := hWs d hd
        infer_instance
      pathConnectedIntersection := by
        rw [hind.isPathConnected_iff, himUV]
        exact hWp d hd
      base := k (zIncl O W F zo)
      baseU := hz₀d
      baseV := hz₀W }
  have hVsimply : SimplyConnectedSpace D.V := by
    have := hWs d hd
    let e : D.V ≃ₜ W d :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        invFun := fun w => ⟨⟨w.1, hWZ' w.1 w.2⟩, w.2⟩
        left_inv := fun v => rfl
        right_inv := fun w => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  let eU : Z ≃ₜ D.U :=
    { toFun := fun z => ⟨k z, hZd z.1 z.2⟩
      invFun := fun u => ⟨u.1.1, by
        have : u.1.1 ∈ Subtype.val '' (U' : Set Z') := ⟨u.1, u.2, rfl⟩
        rw [himU] at this
        exact this⟩
      left_inv := fun z => rfl
      right_inv := fun u => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eUm : FundamentalGroup Z (zIncl O W F zo) →* D.UGroup :=
    FundamentalGroup.map (⟨eU, eU.continuous⟩ : C(Z, D.U)) (zIncl O W F zo)
  let eUs : D.UGroup →* FundamentalGroup Z (zIncl O W F zo) :=
    FundamentalGroup.map (⟨eU.symm, eU.symm.continuous⟩ : C(D.U, Z)) D.baseUPoint
  have heUs : ∀ g, eUs (eUm g) = g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  have heUm : ∀ g, eUm (eUs g) = g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  -- the map `k` on fundamental groups at the disc base point
  have hkU : ∀ g : FundamentalGroup Z (zIncl O W F zo),
      D.inclusionHomU (eUm g) = FundamentalGroup.map k _ g := by
    intro g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  -- functoriality of the two inclusions
  have hcomp : ∀ γ : FundamentalGroup O x,
      FundamentalGroup.map k _ (FundamentalGroup.map (zIncl O W F) x γ) =
        FundamentalGroup.map (zIncl O W (insert d F)) x γ := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  set τ₀' : Path (zIncl O W F x) (zIncl O W F zo) := τ₀.map (zIncl O W F).continuous
  set c₁ := FundamentalGroup.fundamentalGroupMulEquivOfPath τ₀'
  -- surjectivity of `k` at the disc base point, then everywhere
  have hksurj₀ : Function.Surjective (FundamentalGroup.map k (zIncl O W F zo)) := by
    intro g
    obtain ⟨u, hu⟩ := vanKampen_surjective D hVsimply g
    refine ⟨eUs u, ?_⟩
    rw [← hkU, heUm]
    exact hu
  have hksurj : Function.Surjective (FundamentalGroup.map k (zIncl O W F x)) :=
    FundamentalGroup.map_surjective_at_of_path k τ₀'.symm hksurj₀
  refine ⟨fun γ hγ => ?_, fun g => ?_⟩
  · set γ' := FundamentalGroup.map (zIncl O W F) x γ
    have hγ' : FundamentalGroup.map k _ γ' = 1 := by rw [hcomp]; exact hγ
    have hγ'' : FundamentalGroup.map k _ (c₁ γ') = 1 := by
      rw [← FundamentalGroup.basepointChange_naturality_apply, hγ', map_one]
    have hδ : eUm (c₁ γ') ∈ Subgroup.normalClosure (Set.range D.overlapHomU) := by
      refine vanKampen_kernel D ?_
      rw [MonoidHom.mem_ker, hkU]
      exact hγ''
    have hφsurj : Function.Surjective eUs := fun g => ⟨eUm g, heUs g⟩
    let ψ : FundamentalGroup O x →* FundamentalGroup Z (zIncl O W F zo) :=
      c₁.toMonoidHom.comp (FundamentalGroup.map (zIncl O W F) x)
    have hψsurj : Function.Surjective ψ := c₁.surjective.comp IH₂
    have hMnormal : (NL.map ψ).Normal := Subgroup.Normal.map inferInstance ψ hψsurj
    have hgenM : Subgroup.normalClosure (eUs '' Set.range D.overlapHomU) ≤ NL.map ψ := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      induction g using Path.Homotopic.Quotient.ind with | mk ℓ'' => ?_
      let ℓ : Path zo zo :=
        { toFun := fun t => ⟨(ℓ'' t).1.1, hWO d hd _ (ℓ'' t).2.2 (ℓ'' t).2.1⟩
          continuous_toFun := by fun_prop
          source' := by
            apply Subtype.ext
            change (ℓ'' 0).1.1 = z₀
            rw [ℓ''.source]
            rfl
          target' := by
            apply Subtype.ext
            change (ℓ'' 1).1.1 = z₀
            rw [ℓ''.target]
            rfl }
      refine ⟨_, hgen zo hz₀W τ₀ ℓ fun t => (ℓ'' t).2.2, ?_⟩
      show Path.Homotopic.Quotient.mk ((τ₀.map (zIncl O W F).continuous).symm.trans
          ((((τ₀.trans ℓ).trans τ₀.symm).map (zIncl O W F).continuous).trans
            (τ₀.map (zIncl O W F).continuous))) =
        Path.Homotopic.Quotient.mk (ℓ.map (zIncl O W F).continuous)
      have hs : Path.Homotopic.Quotient.mk (τ₀.symm.map (zIncl O W F).continuous) =
          (Path.Homotopic.Quotient.mk (τ₀.map (zIncl O W F).continuous)).symm := rfl
      rw [Path.map_trans, Path.map_trans]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hs,
        Path.Homotopic.Quotient.trans_assoc,
        FundamentalGroup.VanKampen.Cocone.PathClass.quotient_symm_trans_cancel,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    have hmem : c₁ γ' ∈ NL.map ψ := by
      rw [← heUs (c₁ γ')]
      have := Subgroup.mem_map_of_mem eUs hδ
      rw [Subgroup.map_normalClosure _ eUs hφsurj] at this
      exact hgenM this
    obtain ⟨κ, hκ, hκψ⟩ := hmem
    have hγκ : FundamentalGroup.map (zIncl O W F) x (γ * κ⁻¹) = 1 := by
      have : FundamentalGroup.map (zIncl O W F) x κ = γ' := c₁.injective hκψ
      rw [map_mul, map_inv, this, mul_inv_cancel]
    have := NL.mul_mem (IH₁ _ hγκ) hκ
    rwa [inv_mul_cancel_right] at this
  · obtain ⟨g', rfl⟩ := hksurj g
    obtain ⟨γ, rfl⟩ := IH₂ g'
    exact ⟨γ, (hcomp γ).symm⟩

/-- Loops of the complement of the deleted points which are trivial in the surface lie in every
normal subgroup containing the conjugated loops of the punctured discs about the deleted points. -/
private theorem loops_normally_generated {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {O : TopologicalSpace.Opens Y} [PathConnectedSpace O] {W : Y → TopologicalSpace.Opens Y}
    (hWc : ∀ d, d ∉ O → d ∈ W d) (hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O)
    (hWs : ∀ d, d ∉ O → SimplyConnectedSpace (W d))
    (hWp : ∀ d, d ∉ O → IsPathConnected ((W d : Set Y) \ {d}))
    (x : O) (NL : Subgroup (FundamentalGroup O x)) [NL.Normal]
    (hgen : ∀ d, d ∉ O → ∀ (y : O), (y : Y) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y),
      (∀ t, (ℓ t : Y) ∈ W d) →
        (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL)
    (γ : FundamentalGroup O x)
    (hγ : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(O, Y)) x γ = 1) :
    γ ∈ NL := by
  classical
  have key : ∀ F : Finset Y, (∀ f ∈ F, f ∉ O) →
      (∀ γ, FundamentalGroup.map (zIncl O W F) x γ = 1 → γ ∈ NL) ∧
        Function.Surjective (FundamentalGroup.map (zIncl O W F) x) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      let r : C(zSet O W ∅, O) := ⟨fun z => ⟨z.1, ((mem_zSet hWc hWO).1 z.2).resolve_right
        (by simp)⟩, by fun_prop⟩
      have hr : ∀ γ, FundamentalGroup.map r _ (FundamentalGroup.map (zIncl O W ∅) x γ) = γ := by
        intro γ
        induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
      have hr' : ∀ g, FundamentalGroup.map (zIncl O W ∅) x (FundamentalGroup.map r _ g) = g := by
        intro g
        induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
      refine ⟨fun γ h => ?_, fun g => ⟨_, hr' g⟩⟩
      rw [← hr γ, h, map_one]
      exact NL.one_mem
    | insert d F hdF ih =>
      intro hF
      have ih' := ih fun f hf => hF f (Finset.mem_insert_of_mem hf)
      exact fill_point hWc hWO hWs hWp x F d (hF d (Finset.mem_insert_self _ _)) hdF NL
        (hgen d (hF d (Finset.mem_insert_self _ _))) ih'.1 ih'.2
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hhom : Path.Homotopic (p.map continuous_subtype_val) (Path.refl (x : Y)) :=
    Path.Homotopic.Quotient.eq.1 hγ
  obtain ⟨H⟩ := hhom
  let Uc : Y → Set Y := fun i => if i ∈ O then (O : Set Y) else (W i : Set Y)
  have hUc : ∀ i, IsOpen (Uc i) := fun i => by
    by_cases hi : i ∈ O
    · simp only [Uc, if_pos hi]
      exact O.isOpen
    · simp only [Uc, if_neg hi]
      exact (W i).isOpen
  have hK : IsCompact (Set.range H) := isCompact_range H.continuous
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Uc hUc (fun k _ => Set.mem_iUnion.2 ⟨k, by
    by_cases hk : k ∈ O
    · simp only [Uc, if_pos hk]
      exact hk
    · simp only [Uc, if_neg hk]
      exact hWc k hk⟩)
  set F := t.filter (· ∉ O)
  have hFO : ∀ f ∈ F, f ∉ O := fun f hf => (Finset.mem_filter.1 hf).2
  have hKZ : ∀ s ∈ Set.range H, s ∈ zSet O W F := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.1 (ht hs)
    by_cases hiO : i ∈ O
    · simp only [Uc, if_pos hiO] at hsi
      exact Or.inl hsi
    · simp only [Uc, if_neg hiO] at hsi
      refine (mem_zSet hWc hWO).2 ?_
      by_cases hsI : s = i
      · subst hsI
        exact Or.inr ⟨Finset.mem_filter.2 ⟨hi, hiO⟩, hiO⟩
      · exact Or.inl (hWO i hiO s hsi hsI)
  have hH' : Path.Homotopic (p.map (zIncl O W F).continuous) (Path.refl (zIncl O W F x)) :=
    ⟨{ toFun := fun st => ⟨H st, hKZ _ ⟨st, rfl⟩⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left := fun t => Subtype.ext (H.apply_zero t)
       map_one_left := fun t => Subtype.ext (H.apply_one t)
       prop' := fun t u hu => Subtype.ext (H.prop' t u hu) }⟩
  refine (key F hFO).1 _ ?_
  change Path.Homotopic.Quotient.mk (p.map (zIncl O W F).continuous) = _
  exact Path.Homotopic.Quotient.eq.2 hH'

/-- A lift of a loop inside the projection of a translation-stable open set stays in it. -/
private theorem lift_stays {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {H : Type*}
    [Group H] [MulAction H E] {p : E → X} (hp : IsQuotientCoveringMap p H) (W : Set E)
    (hWo : IsOpen W) (hst : ∀ g : H, ((fun w => g • w) '' W ∩ W).Nonempty → ∀ w ∈ W, g • w ∈ W)
    {x : X} (γ : Path x x) (hγ : ∀ t, γ t ∈ p '' W) (e : p ⁻¹' {x}) (he : e.1 ∈ W) :
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e).1 ∈ W := by
  set L := hp.isCoveringMap.liftPath γ e.1 (γ.source.trans e.2.symm)
  have hL : ∀ t, p (L t) = γ t := fun t =>
    congrFun (hp.isCoveringMap.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t
  have hT : IsClopen {t | L t ∈ W} := by
    refine ⟨?_, hWo.preimage L.continuous⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨w, hw, hpw⟩ := hγ t
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 ((hL t).trans hpw.symm)
    have : ContinuousConstSMul H E := hp.toContinuousConstSMul
    have hgo : IsOpen ((fun w => g • w) '' W) := isOpenMap_smul g W hWo
    refine Filter.mem_of_superset ((hgo.preimage L.continuous).mem_nhds ⟨w, hw, hg⟩)
      fun s hs hsW => ht ?_
    change L t ∈ W
    rw [← hg]
    exact hst g ⟨L s, hs, hsW⟩ w hw
  have h0 : (0 : unitInterval) ∈ {t | L t ∈ W} := by
    change L 0 ∈ W
    rw [hp.isCoveringMap.liftPath_zero]
    exact he
  have := hT.eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ {t | L t ∈ W} := by rw [this]; exact Set.mem_univ _
  exact h1

/-- In the twice-punctured plane, a loop in the punctured disc about a puncture is, up to
conjugation, a power of any round positive meridian about that puncture. -/
private theorem pdisc_loop_conj {c : ℂ} (hc : c = 0 ∨ c = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2)
    {b z : TwicePuncturedPlane} (q₀ : Path b z) (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    {p₀ : TwicePuncturedPlane} (Q : Path b p₀) (γ : Path p₀ p₀) (hγ : ∀ t, γ t ∈ pDisc c) :
    ∃ (g : FundamentalGroup TwicePuncturedPlane b) (w : ℤ),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans γ).trans Q.symm)) =
        g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) ^ w *
          g⁻¹ := by
  have hCmem : ∀ t, C t ∈ pDisc c := fun t => by
    change ‖(C t).1 - c‖ < 1/2
    rw [hC t, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr
  have hp₀ : p₀ ∈ pDisc c := γ.source ▸ hγ 0
  have hz' : z ∈ pDisc c := C.source ▸ hCmem 0
  have := pDisc_pathConnected hc
  let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let γ' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) γ
    hp₀ hp₀ hγ
  let C' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C
    hz' hz' hCmem
  let σ' : Path (⟨p₀, hp₀⟩ : pDisc c) ⟨z, hz'⟩ := PathConnectedSpace.somePath _ _
  have hβ : pDiscWind hc ⟨p₀, hp₀⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C').trans σ'.symm)) = Multiplicative.ofAdd 1 :=
    (windingHom_conj (pDiscCoord hc) _ _ (Complex.exp_log (pDisc_ne hc ⟨p₀, hp₀⟩))
      (Complex.exp_log (pDisc_ne hc ⟨z, hz'⟩)) σ' C').trans (pDisc_circle_wind hc hr0 ⟨z, hz'⟩ C' hC)
  have hpow := pDisc_eq_pow hc ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ') _ hβ
  set w := Multiplicative.toAdd (pDiscWind hc ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ'))
  set σT := σ'.map ι.continuous
  have e1 : FundamentalGroup.map ι ⟨p₀, hp₀⟩ (Path.Homotopic.Quotient.mk γ') =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  have e2 : FundamentalGroup.map ι ⟨p₀, hp₀⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C').trans σ'.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) := by
    change Path.Homotopic.Quotient.mk (((σ'.trans C').trans σ'.symm).map ι.continuous) = _
    rw [Path.map_trans, Path.map_trans]
    rfl
  have hpowT : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) ^ w := by
    rw [← e1, hpow, map_zpow, e2]
  set cQ := FundamentalGroup.fundamentalGroupMulEquivOfPath Q.symm
  have hQ : ∀ δ : Path p₀ p₀, cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans δ).trans Q.symm)) := by
    intro δ
    rw [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, basepointChange_mk, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  set g : FundamentalGroup TwicePuncturedPlane b :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans σT.symm).trans Q.symm))
  have hconj : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Q.trans ((σT.trans C).trans σT.symm)).trans Q.symm)) =
      g * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) * g⁻¹ := by
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    simp only [g, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      quotient_symm_trans', quotient_symm_symm', Path.Homotopic.Quotient.trans_assoc,
      FundamentalGroup.VanKampen.Cocone.PathClass.quotient_symm_trans_cancel]
  refine ⟨g, w, ?_⟩
  calc FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Q.trans γ).trans Q.symm))
      = cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := (hQ γ).symm
    _ = cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)) ^ w) := by
        rw [hpowT]
    _ = (cQ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((σT.trans C).trans σT.symm)))) ^ w :=
        map_zpow _ _ _
    _ = _ := by rw [hQ, hconj, conj_zpow]

private theorem circle_mem {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2) (θ : ℝ) :
    c + ρ * Complex.exp (θ * Complex.I) ≠ 0 ∧ c + ρ * Complex.exp (θ * Complex.I) ≠ 1 := by
  have hn : ‖ρ * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  rcases hc with rfl | rfl
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [zero_add] at h
      rw [h, norm_zero] at hn
      linarith
    · rw [zero_add] at h
      rw [h, norm_one] at hn
      linarith
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ρ * Complex.exp (θ * Complex.I) = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hn
      linarith
    · have : ρ * Complex.exp (θ * Complex.I) = 0 := by linear_combination h
      rw [this, norm_zero] at hn
      linarith

/-- The positive round circle of radius `ρ < 1/2` about a puncture. -/
private def circlePath {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2) :
    Path (⟨c + ρ, by simpa using circle_mem hc hρ0 hρ 0⟩ : TwicePuncturedPlane)
      ⟨c + ρ, by simpa using circle_mem hc hρ0 hρ 0⟩ :=
  planePath (fun t => c + ρ * Complex.exp (((2 * Real.pi * t : ℝ)) * Complex.I)) (by fun_prop)
    (fun t => circle_mem hc hρ0 hρ _) (by simp) (by simp)

private theorem circlePath_apply {c : ℂ} (hc : c = 0 ∨ c = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1/2)
    (t : unitInterval) :
    (circlePath hc hρ0 hρ t).1 = c + ρ * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
  change c + ρ * Complex.exp (((2 * Real.pi * t : ℝ)) * Complex.I) = _
  push_cast
  ring_nf

/-- Two positive round circles about the same puncture are conjugate. -/
private theorem circles_conj {c : ℂ} (hc : c = 0 ∨ c = 1) {r r₁ : ℝ} (hr0 : 0 < r) (hr : r < 1/2)
    (hr₁0 : 0 < r₁) (hr₁ : r₁ < 1/2) {z z₁ : TwicePuncturedPlane} (C : Path z z) (C₁ : Path z₁ z₁)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
    (hC₁ : ∀ t : unitInterval, (C₁ t).1 = c + r₁ * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    ∃ σ : Path z z₁, Path.Homotopic.Quotient.mk C = Path.Homotopic.Quotient.mk ((σ.trans C₁).trans σ.symm) := by
  have hCm := circle_in_pDisc hr0 hr C hC
  have hC₁m := circle_in_pDisc hr₁0 hr₁ C₁ hC₁
  have hz : z ∈ pDisc c := C.source ▸ hCm 0
  have hz₁ : z₁ ∈ pDisc c := C₁.source ▸ hC₁m 0
  have := pDisc_pathConnected hc
  let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let C' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C
    hz hz hCm
  let C₁' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C₁
    hz₁ hz₁ hC₁m
  let σ' : Path (⟨z, hz⟩ : pDisc c) ⟨z₁, hz₁⟩ := PathConnectedSpace.somePath _ _
  have hα : pDiscWind hc ⟨z, hz⟩ (Path.Homotopic.Quotient.mk C') = Multiplicative.ofAdd 1 :=
    pDisc_circle_wind hc hr0 ⟨z, hz⟩ C' hC
  have hβ : pDiscWind hc ⟨z, hz⟩
      (Path.Homotopic.Quotient.mk ((σ'.trans C₁').trans σ'.symm)) = Multiplicative.ofAdd 1 :=
    (windingHom_conj (pDiscCoord hc) _ _ (Complex.exp_log (pDisc_ne hc ⟨z, hz⟩))
      (Complex.exp_log (pDisc_ne hc ⟨z₁, hz₁⟩)) σ' C₁').trans
        (pDisc_circle_wind hc hr₁0 ⟨z₁, hz₁⟩ C₁' hC₁)
  have hpow := pDisc_eq_pow hc ⟨z, hz⟩ (Path.Homotopic.Quotient.mk C') _ hβ
  rw [hα, toAdd_ofAdd, zpow_one] at hpow
  refine ⟨σ'.map ι.continuous, ?_⟩
  have := congrArg (FundamentalGroup.map ι ⟨z, hz⟩) hpow
  change Path.Homotopic.Quotient.mk (C'.map ι.continuous) =
    Path.Homotopic.Quotient.mk (((σ'.trans C₁').trans σ'.symm).map ι.continuous) at this
  rw [Path.map_trans, Path.map_trans] at this
  exact this

/-- Deck elements are unchanged by composing the covering with a homeomorphism of the base. -/
private theorem deck_homeomorph_comp {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] {H : Type*} [Group H] [MulAction H E] {p : E → X}
    (hp : IsQuotientCoveringMap p H) (h : X ≃ₜ Y) (o : E) (γ : FundamentalGroup X (p o)) :
    (hp.homeomorph_comp h).fundamentalGroupToMulOpposite (⟨o, rfl⟩ : (h ∘ p) ⁻¹' {h (p o)})
      (FundamentalGroup.map ⟨h, h.continuous⟩ (p o) γ) =
      hp.fundamentalGroupToMulOpposite (⟨o, rfl⟩ : p ⁻¹' {p o}) γ := by
  set hP := hp.homeomorph_comp h
  rw [hP.fundamentalGroupToMulOpposite_apply_eq_Iff, hp.unop_fundamentalGroupToMulOpposite_smul]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ₀ => ?_
  have hL : hP.isCoveringMap.liftPath ((γ₀.map h.continuous : Path (h (p o)) (h (p o))) :
      C(unitInterval, Y)) o (by simp) =
      hp.isCoveringMap.liftPath γ₀ o (by simp) := by
    symm
    refine (hP.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · change h (p (hp.isCoveringMap.liftPath γ₀ o _ t)) = h (γ₀ t)
      rw [← Function.comp_apply (f := p), hp.isCoveringMap.liftPath_lifts]
      rfl
    · exact hp.isCoveringMap.liftPath_zero _ _ _
  change hp.isCoveringMap.liftPath γ₀ o _ 1 = hP.isCoveringMap.liftPath _ o _ 1
  rw [hL]

/-- A cyclic group of order `n` maps to any group element of order dividing `n`. -/
private def zmodHom {Q : Type*} [Group Q] (n : ℕ) (g : Q) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* Q :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift n ⟨zmultiplesHom (Additive Q) (Additive.ofMul g), by
      change ((n : ℤ) • Additive.ofMul g : Additive Q) = 0
      rw [natCast_zsmul, ← ofMul_pow, hg]
      rfl⟩)

private theorem zmodHom_one {Q : Type*} [Group Q] (n : ℕ) (g : Q) (hg : g ^ n = 1) :
    zmodHom n g hg (Multiplicative.ofAdd 1) = g := by
  change Additive.toMul (ZMod.lift n _ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n)))) = g
  rw [toAdd_ofAdd, show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm, ZMod.lift_coe]
  simp

private theorem multiplicative_zmod_ext {Q : Type*} [Group Q] (n : ℕ)
    {φ ψ : Multiplicative (ZMod n) →* Q} (h : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) :
    φ = ψ := by
  refine MonoidHom.ext fun z => ?_
  have hz : z = (Multiplicative.ofAdd (1 : ZMod n)) ^ ((Multiplicative.toAdd z).cast : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [hz, map_zpow, map_zpow, h]

/-- The free product of two finite cyclic groups is the quotient of the free group of rank two
by the normal closure of the powers of the generators. -/
private def coprodQuotientEquiv (a b : ℕ) :
    FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
        ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2))) ≃*
      Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) := by
  set R := Subgroup.normalClosure
    ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2)))
  let φ₀ : FreeGroup (Fin 2) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) :=
    FreeGroup.lift ![Monoid.Coprod.inl (Multiplicative.ofAdd 1),
      Monoid.Coprod.inr (Multiplicative.ofAdd 1)]
  have hR : R ≤ φ₀.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro r (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
      change (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod a))) ^ a = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      simp
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
      change (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod b))) ^ b = 1
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
      simp
  let Φ := QuotientGroup.lift R φ₀ hR
  have h0 : ((QuotientGroup.mk (FreeGroup.of 0) : FreeGroup (Fin 2) ⧸ R)) ^ a = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
  have h1 : ((QuotientGroup.mk (FreeGroup.of 1) : FreeGroup (Fin 2) ⧸ R)) ^ b = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)
  let Ψ : Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) →*
      FreeGroup (Fin 2) ⧸ R :=
    Monoid.Coprod.lift (zmodHom a _ h0) (zmodHom b _ h1)
  refine MulEquiv.ofBijective Φ ⟨?_, ?_⟩
  · have hΨΦ : Ψ.comp Φ = MonoidHom.id _ := by
      refine QuotientGroup.monoidHom_ext R ?_
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · change Ψ (φ₀ (FreeGroup.of 0)) = (QuotientGroup.mk (FreeGroup.of 0) : FreeGroup (Fin 2) ⧸ R)
        rw [FreeGroup.lift_apply_of]
        change Ψ (Monoid.Coprod.inl _) = _
        rw [Monoid.Coprod.lift_apply_inl, zmodHom_one]
      · change Ψ (φ₀ (FreeGroup.of 1)) = (QuotientGroup.mk (FreeGroup.of 1) : FreeGroup (Fin 2) ⧸ R)
        rw [FreeGroup.lift_apply_of]
        change Ψ (Monoid.Coprod.inr _) = _
        rw [Monoid.Coprod.lift_apply_inr, zmodHom_one]
    intro u v huv
    have := congrArg Ψ huv
    rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hΨΦ] at this
  · have hΦΨ : Φ.comp Ψ = MonoidHom.id _ := by
      refine Monoid.Coprod.hom_ext (multiplicative_zmod_ext a ?_) (multiplicative_zmod_ext b ?_)
      · change Φ (Ψ (Monoid.Coprod.inl _)) = Monoid.Coprod.inl _
        rw [Monoid.Coprod.lift_apply_inl, zmodHom_one]
        change φ₀ (FreeGroup.of 0) = _
        rw [FreeGroup.lift_apply_of]
        rfl
      · change Φ (Ψ (Monoid.Coprod.inr _)) = Monoid.Coprod.inr _
        rw [Monoid.Coprod.lift_apply_inr, zmodHom_one]
        change φ₀ (FreeGroup.of 1) = _
        rw [FreeGroup.lift_apply_of]
        rfl
    intro w
    exact ⟨Ψ w, by rw [← MonoidHom.comp_apply, hΦΨ, MonoidHom.id_apply]⟩


/-- Small rotation discs about a point: precisely invariant, stable under the stabilizer, free
off the centre, simply connected, connected when punctured. -/
private theorem rotation_disc
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (d : S) (N : Set S) (hN : IsOpen N) (hdN : d ∈ N) :
    ∃ W : TopologicalSpace.Opens S, d ∈ W ∧ (W : Set S) ⊆ N ∧
      (∀ g : G, ((fun w => g • w) '' (W : Set S) ∩ W).Nonempty → g ∈ MulAction.stabilizer G d) ∧
      (∀ g ∈ MulAction.stabilizer G d, ∀ w ∈ W, g • w ∈ W) ∧
      (∀ w ∈ W, w ≠ d → ∀ g : G, g • w = w → g = 1) ∧
      SimplyConnectedSpace W ∧ IsPathConnected ((W : Set S) \ {d}) := by
  let a : ComplexGeometry.Atlas ℂ S := ⟨inferInstance, inferInstance⟩
  have hG : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun p : S => g • p) := hhol
  have hspec := ComplexGeometry.centeredChart_spec a d
  obtain ⟨c, hinj, -, -⟩ := effective_rotation (G := G) a hG d (ComplexGeometry.centeredChart a d)
    hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
  set κ := c.coordinate
  have hd0 : κ d = 0 := c.value_center
  have hopen : IsOpen (κ '' (κ.source ∩ N)) := κ.isOpen_image_source_inter hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨d, ⟨c.center, hdN⟩, hd0⟩
  have hsubT : Metric.ball (0 : ℂ) ρ ⊆ κ.target := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := hball hz
    exact κ.map_source hv.1
  have hWo : IsOpen (κ.symm '' Metric.ball 0 ρ) := by
    rw [κ.symm_image_eq_source_inter_preimage hsubT]
    exact κ.continuousOn.isOpen_inter_preimage κ.open_source Metric.isOpen_ball
  have hWsrc : κ.symm '' Metric.ball 0 ρ ⊆ κ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact κ.map_target (hsubT hz)
  have hmemW : ∀ w ∈ κ.source, ‖κ w‖ < ρ → w ∈ κ.symm '' Metric.ball 0 ρ := fun w hw hwρ =>
    ⟨κ w, by simpa using hwρ, κ.left_inv hw⟩
  have hnormW : ∀ w ∈ κ.symm '' Metric.ball 0 ρ, ‖κ w‖ < ρ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [κ.right_inv (hsubT hz)]
    simpa using hz
  have hchar : ∀ h : MulAction.stabilizer G d, ‖(c.character h : ℂ)‖ = 1 := fun h =>
    Complex.norm_eq_one_of_pow_eq_one ((c.effective_image _).1 ⟨h, rfl⟩) c.order_pos.ne'
  refine ⟨⟨_, hWo⟩, ⟨0, Metric.mem_ball_self hρ, by rw [← hd0]; exact κ.left_inv c.center⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, hvz⟩ := hball hz
    rw [← hvz, κ.left_inv hv.1]
    exact hv.2
  · intro g ⟨w, ⟨v, hv, hvw⟩, hw⟩
    exact c.precise g ⟨w, ⟨v, hWsrc hv, hvw⟩, hWsrc hw⟩
  · intro g hg w hw
    have hgs := c.invariant ⟨g, hg⟩ w (hWsrc hw)
    refine hmemW _ hgs ?_
    rw [c.equivariant ⟨g, hg⟩ w (hWsrc hw), norm_mul, hchar, one_mul]
    exact hnormW w hw
  · intro w hw hwd g hg
    have hgs : g ∈ MulAction.stabilizer G d := c.precise g ⟨w, ⟨w, hWsrc hw, hg⟩, hWsrc hw⟩
    have hκw : κ w ≠ 0 := by
      intro h0
      apply hwd
      rw [← κ.left_inv (hWsrc hw), h0, ← hd0, κ.left_inv c.center]
    have hχ : (c.character ⟨g, hgs⟩ : ℂ) = 1 := by
      have := c.equivariant ⟨g, hgs⟩ w (hWsrc hw)
      change κ (g • w) = _ at this
      rw [hg] at this
      have h2 : (c.character ⟨g, hgs⟩ : ℂ) * κ w = 1 * κ w := by rw [← this, one_mul]
      exact mul_right_cancel₀ hκw h2
    have h1 : c.character ⟨g, hgs⟩ = 1 := Units.ext hχ
    have := hinj (h1.trans (map_one c.character).symm)
    exact congrArg Subtype.val this
  · exact ball_image_simply κ 0 hρ hsubT
  · have himg : (κ.symm '' Metric.ball 0 ρ) \ {d} = κ.symm '' (Metric.ball 0 ρ \ {0}) := by
      ext w
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hzd⟩
        refine ⟨z, ⟨hz, fun hz0 => hzd ?_⟩, rfl⟩
        rw [Set.mem_singleton_iff] at hz0 ⊢
        rw [hz0, ← hd0, κ.left_inv c.center]
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun hzd => hz0 ?_⟩
        rw [Set.mem_singleton_iff] at hzd ⊢
        rw [← hd0, ← hzd, κ.right_inv (hsubT hz)]
    change IsPathConnected ((κ.symm '' Metric.ball 0 ρ) \ {d})
    rw [himg]
    exact (punctured_ball_isPathConnected 0 hρ).image' (κ.continuousOn_symm.mono
      (Set.sdiff_subset.trans hsubT))

/-- The deck transformation of a positive meridian about a cone value generates the stabilizer of
a cone point, so its order is the cone order. -/
private theorem cone_order
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (P : O → TwicePuncturedPlane) (hP : IsQuotientCoveringMap P G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (hPf : ∀ o : O, (P o).1 = full (Quotient.mk _ (o : S)))
    {c : ℂ} (hc : c = 0 ∨ c = 1) (n : ℕ)
    (hn : ∀ y : S, full (Quotient.mk _ y) = c → Nat.card (MulAction.stabilizer G y) = n)
    (x : O) {r : ℝ} (hr0 : 0 < r) (hr : r < 1/2) {z : TwicePuncturedPlane}
    (q₀ : Path (P x) z) (C : Path z z)
    (hC : ∀ t : unitInterval, (C t).1 = c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    orderOf (hP.fundamentalGroupToMulOpposite (⟨x, rfl⟩ : P ⁻¹' {P x})
      (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm))).unop = n := by
  classical
  set πS : S → MulAction.orbitRel.Quotient G S := Quotient.mk _
  -- a cone point over `c` and a small rotation disc about it
  set y : S := (full.symm c).out
  have hy : full (πS y) = c := by
    change full (Quotient.mk _ (full.symm c).out) = c
    rw [Quotient.out_eq, Homeomorph.apply_symm_apply]
  have hcont : Continuous fun w : S => full (πS w) := full.continuous.comp continuous_quotient_mk'
  obtain ⟨W₁, hyW, hWN, hprec, hstab, hfreeW, -, hWp⟩ := rotation_disc hhol y
    ((fun w : S => full (πS w)) ⁻¹' Metric.ball c (1/2))
    (Metric.isOpen_ball.preimage hcont) (by simp [hy])
  have hWO : ∀ w ∈ W₁, w ≠ y → w ∈ O := fun w hw hwy => (hfree w).2 (hfreeW w hw hwy)
  have hAo : IsOpen ((fun w : S => full (πS w)) '' (W₁ : Set S)) := by
    rw [← Set.image_image full πS]
    exact full.isOpenMap _ (isOpenMap_quotient_mk'_mul _ W₁.isOpen)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hAo c ⟨y, hyW, hy⟩
  set r' := min (r₁ / 2) (1/4)
  have hr'0 : 0 < r' := lt_min (by linarith) (by norm_num)
  have hr' : r' < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr'r₁ : r' < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set z₁ : TwicePuncturedPlane := ⟨c + r', by simpa using circle_mem hc hr'0 hr' 0⟩
  let C₁ : Path z₁ z₁ := circlePath hc hr'0 hr'
  -- every point of the small circle comes from the disc minus its centre
  have hfrom : ∀ v : TwicePuncturedPlane, ‖v.1 - c‖ < r₁ → ∃ o : O, (o : S) ∈ W₁ ∧ P o = v := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hball (show v.1 ∈ Metric.ball c r₁ by rwa [Metric.mem_ball, dist_eq_norm])
    have hwy : w ≠ y := by
      rintro rfl
      have hvc : v.1 = c := hwv.symm.trans hy
      rcases hc with rfl | rfl
      · exact v.2.1 hvc
      · exact v.2.2 hvc
    refine ⟨⟨w, hWO w hw hwy⟩, hw, Subtype.ext ?_⟩
    rw [hPf]
    exact hwv
  have hC₁r : ∀ t, ‖(C₁ t).1 - c‖ < r₁ := fun t => by
    rw [circlePath_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr'0.le,
      show (2 * Real.pi * Complex.I * (t : ℝ) : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr'r₁
  obtain ⟨o₁, ho₁W, ho₁⟩ := hfrom z₁ (by
    change ‖c + (r' : ℂ) - c‖ < r₁
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr'0.le]
    exact hr'r₁)
  -- the lift of the small circle stays in the disc
  set W : Set O := {o | (o : S) ∈ W₁}
  have hWopen : IsOpen W := W₁.isOpen.preimage continuous_subtype_val
  have hst : ∀ g : G, ((fun w => g • w) '' W ∩ W).Nonempty → ∀ w ∈ W, g • w ∈ W := by
    rintro g ⟨_, ⟨w, hw, rfl⟩, hgw⟩ v hv
    have hg : g ∈ MulAction.stabilizer G y :=
      hprec g ⟨g • (w : S), ⟨w, hw, rfl⟩, by rw [← hact]; exact hgw⟩
    change ((g • v : O) : S) ∈ W₁
    rw [hact]
    exact hstab g hg v hv
  set e₁ : P ⁻¹' {z₁} := ⟨o₁, ho₁⟩
  have hstays := lift_stays hP W hWopen hst C₁ (fun t => by
    obtain ⟨o, ho, hPo⟩ := hfrom _ (hC₁r t)
    exact ⟨o, ho, hPo⟩) e₁ ho₁W
  set m₁ := hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk C₁) e₁
  obtain ⟨k₁, hk₁⟩ := hP.apply_eq_iff_mem_orbit.1 (m₁.2.trans e₁.2.symm)
  have hk₁stab : k₁ ∈ MulAction.stabilizer G y := by
    refine hprec k₁ ⟨(m₁ : O), ⟨o₁, ho₁W, ?_⟩, hstays⟩
    show k₁ • (o₁ : S) = ((m₁ : O) : S)
    rw [← hact]
    exact congrArg Subtype.val hk₁
  set h₁ := (hP.fundamentalGroupToMulOpposite e₁ (Path.Homotopic.Quotient.mk C₁)).unop
  have hh₁ : h₁ = k₁ := by
    have := (hP.fundamentalGroupToMulOpposite_apply_eq_Iff (e := e₁)
      (γ := Path.Homotopic.Quotient.mk C₁) (g := MulOpposite.op k₁)).2 (by
        rw [MulOpposite.unop_op]
        exact hk₁)
    change (hP.fundamentalGroupToMulOpposite e₁ _).unop = k₁
    rw [this, MulOpposite.unop_op]
  -- the stabilizer is generated by `h₁`
  have ho₁y : (o₁ : S) ≠ y := by
    intro h
    have h1 : full (πS (o₁ : S)) = c + r' := by rw [← hPf, ho₁]
    rw [h, hy] at h1
    have : (r' : ℂ) = 0 := by linear_combination -h1
    exact hr'0.ne' (by exact_mod_cast this)
  have hC₁disc : ∀ t, C₁ t ∈ pDisc c :=
    circle_in_pDisc hr'0 hr' C₁ (circlePath_apply hc hr'0 hr')
  have hz₁ : z₁ ∈ pDisc c := C₁.source ▸ hC₁disc 0
  have hdisc : ∀ o : O, (o : S) ∈ W₁ → P o ∈ pDisc c := fun o ho => by
    change ‖(P o).1 - c‖ < 1/2
    rw [hPf]
    have := hWN ho
    rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  -- the stabilizer is generated by `h₁`
  have hgen : ∀ k ∈ MulAction.stabilizer G y, k ∈ Subgroup.zpowers h₁ := by
    intro k hk
    have hky : k • (o₁ : S) ∈ W₁ := hstab k hk o₁ ho₁W
    have hkne : k • (o₁ : S) ≠ y := by
      intro h
      apply ho₁y
      have : (o₁ : S) = k⁻¹ • y := by rw [← h, inv_smul_smul]
      rw [this]
      exact (MulAction.mem_stabilizer_iff.1 (inv_mem hk))
    obtain ⟨lamS, hlamS⟩ := hWp.joinedIn (o₁ : S) ⟨ho₁W, ho₁y⟩ (k • (o₁ : S)) ⟨hky, hkne⟩
    let lam : Path o₁ (k • o₁) :=
      { toFun := fun t => ⟨lamS t, hWO _ (hlamS t).1 (hlamS t).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext lamS.source
        target' := Subtype.ext (by rw [hact]; exact lamS.target) }
    have hPk : P (k • o₁) = z₁ := (hP.map_smul k).trans ho₁
    have hdeck := deck_of_path hP ho₁ hPk lam k rfl
    let ℓ : Path z₁ z₁ := (lam.map hP.continuous).cast ho₁.symm hPk.symm
    have hℓ : ∀ t, ℓ t ∈ pDisc c := fun t => hdisc (lam t) (hlamS t).1
    let ι : C(pDisc c, TwicePuncturedPlane) := ⟨Subtype.val, continuous_subtype_val⟩
    let ℓ' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) ℓ
      hz₁ hz₁ hℓ
    let C₁' := FundamentalGroup.VanKampen.Cocone.pathIn (S := (pDisc c : Set TwicePuncturedPlane)) C₁
      hz₁ hz₁ hC₁disc
    have hpow := pDisc_eq_pow hc ⟨z₁, hz₁⟩ (Path.Homotopic.Quotient.mk ℓ')
      (Path.Homotopic.Quotient.mk C₁')
      (pDisc_circle_wind hc hr'0 ⟨z₁, hz₁⟩ C₁' (circlePath_apply hc hr'0 hr'))
    set w := Multiplicative.toAdd (pDiscWind hc ⟨z₁, hz₁⟩ (Path.Homotopic.Quotient.mk ℓ'))
    have hpowT : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk C₁) ^ w := by
      have := congrArg (FundamentalGroup.map ι ⟨z₁, hz₁⟩) hpow
      rw [map_zpow] at this
      exact this
    refine Subgroup.mem_zpowers_iff.2 ⟨w, ?_⟩
    rw [← hdeck]
    change _ = (hP.fundamentalGroupToMulOpposite e₁
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))).unop
    rw [hpowT, map_zpow, MulOpposite.unop_zpow]
  have hzp : Subgroup.zpowers h₁ = MulAction.stabilizer G y := by
    refine le_antisymm ?_ hgen
    rw [Subgroup.zpowers_le, hh₁]
    exact hk₁stab
  have hord₁ : orderOf h₁ = n := by
    rw [← Nat.card_zpowers, hzp]
    exact hn y hy
  -- the given meridian is conjugate to the small circle
  obtain ⟨σ, hσ⟩ := circles_conj hc hr0 hr hr'0 hr' C C₁ hC (circlePath_apply hc hr'0 hr')
  set e₀ : P ⁻¹' {P x} := ⟨x, rfl⟩
  have hν : (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) :
      Path.Homotopic.Quotient (P x) (P x)) =
      ((Path.Homotopic.Quotient.mk (q₀.trans σ)).trans (Path.Homotopic.Quotient.mk C₁)).trans
        (Path.Homotopic.Quotient.mk (q₀.trans σ)).symm := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hσ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      quotient_symm_trans', Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨g, hg⟩ := hP.exists_toPermFiber_eq e₁
    (hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (q₀.trans σ)) e₀)
  have hconj : (hP.fundamentalGroupToMulOpposite e₀
      (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm))).unop = g * h₁ * g⁻¹ := by
    rw [hν, deck_conj, ← hg, deck_translate]
  rw [hconj, ← hord₁]
  exact (MulEquiv.orderOf_eq (MulAut.conj g) h₁)

theorem peripheral_normal_closure
    (hhol : ∀ g : G, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun x : S => g • x))
    (O : TopologicalSpace.Opens S) [MulAction G O]
    (hact : ∀ (g : G) (x : O), ((g • x : O) : S) = g • (x : S))
    (hfree : ∀ x : S, x ∈ O ↔ ∀ g : G, g • x = x → g = 1)
    (hdisc : DiscreteTopology ↥((O : Set S)ᶜ))
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G O)) G)
    (full : MulAction.orbitRel.Quotient G S ≃ₜ ℂ)
    (reg : MulAction.orbitRel.Quotient G O ≃ₜ TwicePuncturedPlane)
    (hreg : ∀ x : O, (reg (Quotient.mk _ x)).val = full (Quotient.mk _ (x : S)))
    (a b : ℕ)
    (horders : ∀ x : S,
      Nat.card (MulAction.stabilizer G x) =
        if full (Quotient.mk _ x) = 0 then a else if full (Quotient.mk _ x) = 1 then b else 1)
    (x : O) (mark : FreeGroup (Fin 2) ≃* TraversalGroup (Quotient.mk (MulAction.orbitRel G O) x))
    (hm0 : IsPositiveMeridian (reg (Quotient.mk _ x)) 0
      (traversalMap ⟨reg,reg.continuous⟩ (Quotient.mk _ x) (mark (FreeGroup.of 0))))
    (hm1 : IsPositiveMeridian (reg (Quotient.mk _ x)) 1
      (traversalMap ⟨reg,reg.continuous⟩ (Quotient.mk _ x) (mark (FreeGroup.of 1)))) :
    (endpointHom (Quotient.mk (MulAction.orbitRel G O)) hp (Quotient.mk _ x) x rfl).ker =
      Subgroup.normalClosure {mark (FreeGroup.of 0)^a, mark (FreeGroup.of 1)^b} ∧
    Nonempty (G ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))) := by
  classical
  let πS : S → MulAction.orbitRel.Quotient G S := Quotient.mk _
  let q : O → MulAction.orbitRel.Quotient G O := Quotient.mk (MulAction.orbitRel G O)
  let x₀ := q x
  -- the complement of the deleted points is path connected
  have hOpc : PathConnectedSpace O := by
    have := discrete_complement_connected (S := S) ((O : Set S)ᶜ) O.isOpen.isClosed_compl hdisc
      ⟨x, by simp⟩
    exact (Homeomorph.setCongr (compl_compl (O : Set S))).surjective.pathConnectedSpace
      (Homeomorph.setCongr (compl_compl (O : Set S))).continuous
  -- the covering in the coordinates of the twice-punctured plane
  let P : O → TwicePuncturedPlane := reg ∘ q
  have hP : IsQuotientCoveringMap P G := hp.homeomorph_comp reg
  have hPf : ∀ o : O, (P o).1 = full (πS (o : S)) := fun o => hreg o
  let E := endpointHom q hp x₀ x rfl
  have hex := endpoint_exact q hp x₀ x rfl
  -- deck elements of the two meridians
  have hdeck : ∀ μ : FundamentalGroup _ x₀,
      (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ μ) =
        hP.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ μ) :=
    fun μ => (deck_homeomorph_comp hp reg x μ).symm
  have hcard : ∀ (i : Fin 2) (y : S), full (πS y) = (i : ℂ) →
      Nat.card (MulAction.stabilizer G y) = ![a, b] i := by
    intro i y hy
    rw [horders y]
    fin_cases i
    · simp only [Nat.cast_zero] at hy
      simp [πS] at hy
      simp [hy]
    · simp only [Nat.cast_one] at hy
      simp [πS] at hy
      simp [hy]
  have hmark : ∀ i : Fin 2, IsPositiveMeridian (reg x₀) (i : ℂ)
      (traversalMap ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i))) := by
    intro i
    fin_cases i
    · simpa using hm0
    · simpa using hm1
  have hci : ∀ i : Fin 2, ((i : ℂ) = 0 ∨ (i : ℂ) = 1) := by
    intro i
    fin_cases i <;> simp
  have horder : ∀ i : Fin 2, orderOf (E (mark (FreeGroup.of i))) = ![a, b] i := by
    intro i
    obtain ⟨r, hr0, hr, z, hz, q₀, C, hC, hα⟩ := hmark i
    rw [endpointHom_apply, hdeck]
    have hmap : FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i)).unop =
        Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) := by
      rw [← hα, traversalMap_apply]
      rfl
    rw [hmap]
    exact cone_order hhol O hact hfree P hP full hPf (hci i) _ (hcard i) x hr0 hr q₀ C hC
  set NC := Subgroup.normalClosure
    ({mark (FreeGroup.of 0) ^ a, mark (FreeGroup.of 1) ^ b} : Set (TraversalGroup x₀))
  have hgenNC : ∀ i : Fin 2, mark (FreeGroup.of i) ^ (![a, b] i) ∈ NC := by
    intro i
    fin_cases i
    · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
    · exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)
  -- the finite powers are killed
  have hle : NC ≤ E.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      have := pow_orderOf_eq_one (E (mark (FreeGroup.of 0)))
      rwa [horder 0] at this
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      have := pow_orderOf_eq_one (E (mark (FreeGroup.of 1)))
      rwa [horder 1] at this
  -- the subgroup of loops of the free locus mapping into `NC`
  have hNCunop : NC.unop.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_unop] at hn ⊢
    have := (Subgroup.normalClosure_normal (G := TraversalGroup x₀)).conj_mem _ hn
      (MulOpposite.op g)⁻¹
    rw [inv_inv] at this
    rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv, ← mul_assoc]
    exact this⟩
  let qmap := FundamentalGroup.mapOfEq (⟨q, hp.continuous⟩ : C(O, _)) (rfl : q x = x₀)
  let NL : Subgroup (FundamentalGroup O x) := NC.unop.comap qmap
  have hNL : NL.Normal := Subgroup.Normal.comap hNCunop qmap
  -- rotation discs at all points, small enough for the punctured discs of the cone values
  have hW := fun d : S => rotation_disc hhol d
    ((fun w : S => full (πS w)) ⁻¹' Metric.ball (full (πS d)) (1/2))
    (Metric.isOpen_ball.preimage (full.continuous.comp continuous_quotient_mk'))
    (by simp)
  choose W hdW hWN hprec hstab hfreeW hWs hWp using hW
  have hWO : ∀ d, d ∉ O → ∀ w ∈ W d, w ≠ d → w ∈ O := fun d _ w hw hwd =>
    (hfree w).2 (hfreeW d w hw hwd)
  -- the regular endpoint data
  have hR : ∀ γ : FundamentalGroup O x,
      FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (qmap γ) =
        FundamentalGroup.mapOfEq (⟨P, hP.continuous⟩ : C(O, TwicePuncturedPlane)) rfl γ := by
    intro γ
    rw [FundamentalGroup.map_eq_mapOfEq, FundamentalGroup.mapOfEq_comp]
    rfl
  have hgen : ∀ d, d ∉ O → ∀ (y : O), (y : S) ∈ W d → ∀ (τ : Path x y) (ℓ : Path y y),
      (∀ t, (ℓ t : S) ∈ W d) →
        (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm) : FundamentalGroup O x) ∈ NL := by
    intro d hd y hy τ ℓ hℓ
    -- the cone value of `d`
    have hcone : full (πS d) = 0 ∨ full (πS d) = 1 := by
      obtain ⟨g, hgd, hg1⟩ : ∃ g : G, g • d = d ∧ g ≠ 1 := by
        by_contra hcon
        push Not at hcon
        exact hd ((hfree d).2 fun g hg => hcon g hg)
      have hne : Nat.card (MulAction.stabilizer G d) ≠ 1 := by
        rw [Ne, Subgroup.card_eq_one]
        intro h
        have : g ∈ MulAction.stabilizer G d := hgd
        rw [h, Subgroup.mem_bot] at this
        exact hg1 this
      rw [horders d] at hne
      by_cases h0 : full (πS d) = 0
      · exact Or.inl h0
      · by_cases h1 : full (πS d) = 1
        · exact Or.inr h1
        · simp [πS, h0, h1] at hne
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (i : ℂ) = full (πS d) := by
      rcases hcone with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    obtain ⟨r, hr0, hr, z, hz, q₀, C, hC, hα⟩ := hmark i
    have hmap : FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ (mark (FreeGroup.of i)).unop =
        Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm) := by
      rw [← hα, traversalMap_apply]
      rfl
    have hℓP : ∀ t, (ℓ.map hP.continuous) t ∈ pDisc (i : ℂ) := fun t => by
      change ‖(P (ℓ t)).1 - (i : ℂ)‖ < 1/2
      rw [hPf, hi]
      have := hWN d (hℓ t)
      rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨g, w, hgw⟩ := pdisc_loop_conj (hci i) hr0 hr q₀ C hC (τ.map hP.continuous)
      (ℓ.map hP.continuous) hℓP
    set Γ := qmap (Path.Homotopic.Quotient.mk ((τ.trans ℓ).trans τ.symm))
    set μ := (mark (FreeGroup.of i)).unop
    let R := FundamentalGroup.mulEquivOfHomeomorph reg (rfl : reg x₀ = reg x₀)
    have hRapp : ∀ u, R u = FundamentalGroup.map ⟨reg, reg.continuous⟩ x₀ u := fun u => by
      rw [FundamentalGroup.mulEquivOfHomeomorph_apply, FundamentalGroup.map_eq_mapOfEq]
    have hRΓ : R Γ = R (R.symm g * μ ^ w * (R.symm g)⁻¹) := by
      have h1 : R Γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((τ.map hP.continuous).trans (ℓ.map hP.continuous)).trans (τ.map hP.continuous).symm)) := by
        rw [hRapp, hR, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
        change Path.Homotopic.Quotient.mk ((((τ.trans ℓ).trans τ.symm).map hP.continuous)) = _
        rw [Path.map_trans, Path.map_trans]
        rfl
      have h2 : R (R.symm g * μ ^ w * (R.symm g)⁻¹) = g * FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((q₀.trans C).trans q₀.symm)) ^ w * g⁻¹ := by
        rw [map_mul, map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, hRapp μ, hmap]
      rw [h1, h2]
      exact hgw
    have hΓ := R.injective hRΓ
    -- the endpoint of `Γ` is trivial
    have hEΓ : E (MulOpposite.op Γ) = 1 := (hex.2.2 _).2 ⟨_, rfl⟩
    rw [endpointHom_apply, MulOpposite.unop_op, hΓ, map_mul, map_mul, map_zpow, map_inv,
      MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_zpow] at hEΓ
    have hpow1 : ((hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ μ).unop) ^ w = 1 := by
      have := congrArg (fun u => (hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (R.symm g)).unop * u *
        ((hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (R.symm g)).unop)⁻¹) hEΓ
      simpa [mul_assoc] using this
    have hdvd : ((![a, b] i : ℕ) : ℤ) ∣ w := by
      rw [← horder i]
      exact orderOf_dvd_iff_zpow_eq_one.2 hpow1
    obtain ⟨k, hk⟩ := hdvd
    change MulOpposite.op Γ ∈ NC
    rw [hΓ, MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_inv, MulOpposite.op_zpow,
      MulOpposite.op_unop, hk, zpow_mul, zpow_natCast]
    have hmem := Subgroup.zpow_mem _ (hgenNC i) k
    have := (Subgroup.normalClosure_normal (G := TraversalGroup x₀)).conj_mem _ hmem
      (MulOpposite.op (R.symm g))⁻¹
    simpa [mul_assoc] using this
  -- every loop of the free locus maps into `NC`
  have hall : ∀ γ : FundamentalGroup O x, γ ∈ NL := fun γ =>
    loops_normally_generated (fun d _ => hdW d) hWO (fun d _ => hWs d) (fun d _ => hWp d) x NL hgen
      γ (Subsingleton.elim _ _)
  have hker : E.ker = NC := by
    refine le_antisymm (fun t ht => ?_) hle
    obtain ⟨γ, hγ⟩ := (hex.2.2 t).1 ht
    have := hall γ
    change MulOpposite.op (qmap γ) ∈ NC at this
    rw [show qmap γ = t.unop from hγ, MulOpposite.op_unop] at this
    exact this
  refine ⟨hker, ⟨?_⟩⟩
  -- the group as a free product of two cyclic groups
  have hmapNC : NC.map mark.symm.toMonoidHom = Subgroup.normalClosure
      ({FreeGroup.of 0 ^ a, FreeGroup.of 1 ^ b} : Set (FreeGroup (Fin 2))) := by
    rw [Subgroup.map_normalClosure _ _ mark.symm.surjective, Set.image_pair]
    simp
  exact (QuotientGroup.quotientKerEquivOfSurjective E hex.1).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      ((QuotientGroup.congr NC _ mark.symm hmapNC).trans (coprodQuotientEquiv a b)))

end N46

end RiemannSurface
