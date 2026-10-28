/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Flow.SmoothDependence
import Lib.Geometry.Manifold.Flow.NormalCrossingDeformation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative deformation of the filled caps at common height

For a filling `A` of radius `ρ` over the parameter interval `[-ε, 1 + ε]`, the filled quotients
for the corrections `0` and `C` are diffeomorphic by a map `D` preserving the height and the
crossing orders of the zero fibre (`CrossingAt`), and, on any prescribed compact annulus
`r ≤ |q| ≤ s` of positive height, the real period coordinates `(n, m)` of the points
`e^{2πi(n + (ζB + aC(q))m)}` (`realPeriodPoint`): `relative_filled_deformation`.

The proof uses the joint quotient of the tube times the open parameter interval, a real
normal-crossing deformation whose fibres are the filled quotients. On its positive-height part,
the field which keeps the real period coordinates fixed while the parameter grows is written in
dense-torus coordinates; it is invariant under the corrected action and descends. The relative
field theorem extends it to a global field with the parameter as time and constant height, tangent
to the divisor branches, and the endpoint map of its flow is `D`. Uniqueness of integral curves
identifies the flow lines through the annulus with the explicit curves of fixed real period
coordinates.
-/

noncomputable section
open Set Function Filter Topology Manifold Asymptotics
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling
universe u v w

/-- `x` is a crossing of order `k` of `h`: in some holomorphic chart at `x`, `h` is the product
of the first `k` coordinates, all of which vanish at `x`. -/
def CrossingAt {d : ℕ} {X : Type v} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (h : X → ℂ) (x : X) (k : ℕ) : Prop :=
  0 < k ∧ k ≤ d ∧ ∃ φ : OpenPartialHomeomorph X (Fin d → ℂ), x ∈ φ.source ∧
    HolOn A.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
    HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) A.charts φ.symm φ.target ∧
    (∀ i : Fin d, i.val < k → φ x i=0) ∧
    ∀ y ∈ φ.source, h y=∏ i : Fin d with i.val < k, φ y i

/-- The point of the filled quotient for the correction `aC` with height `q = e^{2πiζ}` and real
period coordinates `(n, m)`: its dense-torus coordinates are `e^{2πi(n + Q m)}` with the period
matrix `Q = ζB + aC(q)`. -/
def realPeriodPoint {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (a : ℝ)
    (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (n m : Fin g → ℝ) : Filled P (scaledCorrection C a) ρ hρ :=
  filledMk P (scaledCorrection C a) ρ hρ
    (denseTorusPoint P ρ ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
      ((n j:ℂ)+(periodMatrix P.block C a ζ).mulVec (fun i => (m i:ℂ)) j))),
      Complex.exp (2*Real.pi*Complex.I*ζ)),by
      exact ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩⟩)

private theorem pow_order_le {k l : ℕ}
    (h : (fun z : ℂ => z^k) =O[𝓝 0] (fun z : ℂ => z^l)) : l ≤ k := by
  by_contra! hlt
  have hn : ∃ᶠ z in 𝓝 (0:ℂ), z^k ≠ 0 :=
    by
    have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^k ≠ 0 :=
      Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => pow_ne_zero k hz)
    exact Filter.Frequently.filter_mono he.frequently nhdsWithin_le_nhds
  exact h.not_isLittleO hn (isLittleO_pow_pow hlt)

private theorem product_order_le {d k l : ℕ} (hl : l ≤ d) (f : ℂ → Fin d → ℂ)
    (hf : DifferentiableAt ℝ f 0) (h0 : ∀ i : Fin d, i.val < l → f 0 i = 0)
    (heq : ∀ᶠ z in 𝓝 (0:ℂ), z^k = ∏ i : Fin d with i.val < l, f z i) : l ≤ k := by
  have hcoord (i : Fin d) (hi : i ∈ Finset.univ.filter (fun i : Fin d => i.val < l)) :
      (fun z => f z i) =O[𝓝 (0:ℂ)] (fun z : ℂ => z) := by
    have hi' := (Finset.mem_filter.mp hi).2
    simpa only [h0 i hi', sub_zero] using ((differentiableAt_pi.mp hf i).isBigO_sub)
  have hp := IsBigO.finsetProd hcoord
  have hc : (Finset.univ.filter (fun i : Fin d => i.val < l)).card = l := by
    rw [Fin.card_filter_val_lt, min_eq_right hl]
  have hp' : (fun z => ∏ i : Fin d with i.val < l, f z i) =O[𝓝 (0:ℂ)]
      (fun z : ℂ => z^l) := by
    simpa only [Finset.prod_const, hc] using hp
  exact pow_order_le (hp'.congr' (Filter.EventuallyEq.symm heq) Filter.EventuallyEq.rfl)

private theorem crossing_le_of_smooth {d e k l : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin e → ℂ) Y)
    (h : X → ℂ) (h' : Y → ℂ) (f : X → Y)
    (hf : Smooth A.charts B.charts f) (hh : ∀ x, h' (f x) = h x)
    (x : X) (hx : CrossingAt A h x k) (hy : CrossingAt B h' (f x) l) : l ≤ k := by
  let _ := A.charts
  let _ := B.charts
  have := A.manifold
  have := B.manifold
  obtain ⟨_, hk, φ, hxφ, _, hφi, hφz, hφh⟩ := hx
  obtain ⟨_, hl, ψ, hyψ, hψ, _, hψz, hψh⟩ := hy
  have hφi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφi
  have hψ' : ContMDiffOn 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 ψ ψ.source := hψ
  have hφr := ComplexManifold.contMDiffAt_real_of_holomorphic
    (hφi'.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hxφ)))
  have hψr := ComplexManifold.contMDiffAt_real_of_holomorphic
    (hψ'.contMDiffAt (ψ.open_source.mem_nhds hyψ))
  let line : ℂ → Fin d → ℂ := fun z => φ x + fun _ => z
  have hline0 : line 0 = φ x := by ext i; simp [line]
  have hline : ContDiff ℝ ∞ line :=
    contDiff_const.add (contDiff_pi.mpr fun _ => contDiff_id)
  let path : ℂ → X := fun z => φ.symm (line z)
  have hpath0 : path 0 = x := by
    dsimp only [path]
    rw [hline0, φ.left_inv hxφ]
  have hpath : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ path 0 := by
    apply ContMDiffAt.comp 0 _ hline.contMDiff.contMDiffAt
    rw [hline0]
    convert! hφr using 1
  have hfs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ f := hf
  let q : ℂ → Fin e → ℂ := fun z => ψ (f (path z))
  have hq : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ q 0 := by
    apply ContMDiffAt.comp 0 _ ((hfs (path 0)).comp 0 hpath)
    simp only [Function.comp_apply, hpath0]
    convert! hψr using 1
  apply product_order_le hl q ((contMDiffAt_iff_contDiffAt.mp hq).differentiableAt (by simp))
  · intro i hi
    simpa only [q, hpath0] using hψz i hi
  · have hLt : ∀ᶠ z in 𝓝 (0:ℂ), line z ∈ φ.target := by
      apply hline.continuous.continuousAt
      rw [hline0]
      exact φ.open_target.mem_nhds (φ.map_source hxφ)
    have hPt : ∀ᶠ z in 𝓝 (0:ℂ), f (path z) ∈ ψ.source := by
      apply (hfs.continuous.continuousAt.comp hpath.continuousAt)
      simp only [Function.comp_apply, hpath0]
      exact ψ.open_source.mem_nhds hyψ
    filter_upwards [hLt, hPt] with z hz hz'
    have hprod : h (path z) = z^k := by
      rw [hφh (path z) (φ.map_target hz)]
      have hcoord : φ (path z) = line z := φ.right_inv hz
      rw [hcoord]
      calc
        (∏ i : Fin d with i.val < k, line z i) =
            ∏ i : Fin d with i.val < k, z := by
          apply Finset.prod_congr rfl
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [line, Pi.add_apply, hφz i hi, zero_add]
        _ = z^k := by rw [Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hk]
    exact hprod.symm.trans ((hh (path z)).symm.trans (hψh (f (path z)) hz'))

private theorem CrossingAt.height_zero {d k : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Atlas (Fin d → ℂ) X} {h : X → ℂ} {x : X} (hx : CrossingAt A h x k) : h x = 0 := by
  obtain ⟨hk, hkd, φ, hxφ, _, _, hz, hh⟩ := hx
  rw [hh x hxφ]
  let i : Fin d := ⟨0, lt_of_lt_of_le hk hkd⟩
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩) (hz i hk)

private theorem crossing_preserved {d e k : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin e → ℂ) Y)
    (h : X → ℂ) (h' : Y → ℂ) (D : X ≃ₜ Y)
    (hD : Smooth A.charts B.charts D) (hDi : Smooth B.charts A.charts D.symm)
    (hh : ∀ x, h' (D x) = h x)
    (hB : ∀ y, h' y = 0 → ∃ j, CrossingAt B h' y j)
    (x : X) (hx : CrossingAt A h x k) : CrossingAt B h' (D x) k := by
  obtain ⟨j, hj⟩ := hB (D x) ((hh x).trans hx.height_zero)
  have h1 : j ≤ k := crossing_le_of_smooth A B h h' D hD hh x hx hj
  have hhi : ∀ y, h (D.symm y) = h' y := fun y => by
    rw [← hh (D.symm y), D.apply_symm_apply]
  have h2 : k ≤ j := by
    have hx' : CrossingAt A h (D.symm (D x)) k := by simpa only [D.symm_apply_apply] using hx
    exact crossing_le_of_smooth B A h' h D.symm hDi hhi (D x) hj hx'
  exact (le_antisymm h1 h2) ▸ hj

private theorem isOpenQuotientMap_fibre {X : Type u} {B : Type v} {Q : Type w}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Q]
    (S : Set B) (q : X × S → Q) (hq : IsOpenQuotientMap q)
    (p : Q → B) (hp : ∀ z, p (q z) = z.2.val) (a : S) :
    IsOpenQuotientMap (fun x : X => (⟨q (x,a), hp (x,a)⟩ : {y : Q // p y = a.val})) := by
  let e : X ≃ₜ {z : X × S // p (q z) = a.val} :=
    { toFun x := ⟨(x,a), hp (x,a)⟩
      invFun z := z.val.1
      left_inv _ := rfl
      right_inv z := by
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext ((hp z.val).symm.trans z.property).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  exact (hq.restrictPreimage {y : Q | p y = a.val}).comp e.isOpenQuotientMap

private theorem jointProjection_surjective {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    Function.Surjective (jointProjection P C ρ hρ ε) := by
  rintro ⟨y, hy⟩
  obtain ⟨⟨x,a⟩, rfl⟩ := Quotient.mk_surjective y
  exact ⟨(x, ⟨a.val, hy⟩), rfl⟩

private def fibreHomeomorph {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (hq : IsOpenQuotientMap (jointProjection P C ρ hρ ε))
    (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    Filled P (scaledCorrection C a) ρ hρ ≃ₜ
      {x : JointOpen P C ρ hρ ε // (jointHeightParameter P C ρ hρ ε x.val).2.val = a} := by
  let p : JointOpen P C ρ hρ ε → ℝ := fun x => (jointHeightParameter P C ρ hρ ε x.val).2.val
  let ap : Set.Ioo (-ε) (1+ε) := ⟨a,ha⟩
  let j : ToricTube P.fan P.heightOne ρ → {x : JointOpen P C ρ hρ ε // p x = a} :=
    fun x => ⟨jointProjection P C ρ hρ ε (x,ap), rfl⟩
  have hj : IsOpenQuotientMap j :=
    isOpenQuotientMap_fibre (Set.Ioo (-ε) (1+ε)) (jointProjection P C ρ hρ ε) hq p
      (fun _ => rfl) ap
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  let _ := jointAction P C ρ hρ ε
  have heq : ∀ x y, MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ) x y ↔ j x = j y := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Quotient.sound ⟨m, Prod.ext hm rfl⟩
    · intro h
      have h' := congrArg (fun z => z.val.val) h
      obtain ⟨m, hm⟩ := Quotient.exact h'
      exact ⟨m, congrArg Prod.fst hm⟩
  exact (Homeomorph.Quotient.congrRight heq).trans (Topology.IsQuotientMap.homeomorph (f := ⟨j, hj.continuous⟩) hj.isQuotientMap)

private def familyOfCharts {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace ((Fin n → ℂ) × ℝ) M] (p : M → ℝ) (h : M → ℂ)
    (hc : ∀ x : M,
      ∃ e : OpenPartialHomeomorph M ((Fin n → ℂ) × ℝ), x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source, h y = ∏ i, (e y).1 i ∧ p y = (e y).2) :
    NormalCrossingDeformation.Family n M := by
  choose e he hs hsi hcoord using hc
  let c : M → PartialDiffeomorph 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ)
      M ((Fin n → ℂ) × ℝ) ∞ := fun x =>
    { toPartialEquiv := (e x).toPartialEquiv
      open_source := (e x).open_source
      open_target := (e x).open_target
      contMDiffOn_toFun := hs x
      contMDiffOn_invFun := hsi x }
  have hcs (x : M) : ContMDiffAt 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ (c x) x :=
    (c x).contMDiffOn.contMDiffAt ((c x).open_source.mem_nhds (he x))
  refine
    { parameter := p
      height := h
      charts := c
      centered := he
      coordinates := fun _ => Finset.univ
      parameter_chart := fun x y hy => (hcoord x y hy).2
      height_chart := fun x y hy => by simpa [c] using (hcoord x y hy).1
      parameter_smooth := ?_
      height_smooth := ?_ }
  · intro x
    have hp := (contDiff_snd.contMDiff.contMDiffAt).comp x (hcs x)
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (he x)] with y hy
    exact (hcoord x y hy).2
  · have hP : ContDiff ℝ ∞ (fun w : (Fin n → ℂ) × ℝ => ∏ i, w.1 i) := by
      exact contDiff_prod fun i _ => (contDiff_apply ℝ ℂ i).comp contDiff_fst
    intro x
    have hp := hP.contMDiff.contMDiffAt.comp x (hcs x)
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (he x)] with y hy
    exact (hcoord x y hy).1

open NormalCrossingDeformation
private theorem contMDiffAt_fibre_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (D : Family n M) (a : ℝ) {f : X → Fibre D a} {x : X} :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Fin n → ℂ) ∞ f x ↔
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ (fun y => (f y).val) x := by
  have := fibre_manifold D a
  constructor
  · intro hf
    let z := f x
    have hz : z ∈ (NormalCrossingDeformation.fibreChart D a z).source := D.centered z.val
    have hc : ContMDiffAt 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Fin n → ℂ) ∞ (NormalCrossingDeformation.fibreChart D a z) z :=
      (contMDiffOn_chart (x := z)).contMDiffAt ((NormalCrossingDeformation.fibreChart D a z).open_source.mem_nhds hz)
    have hpair : ContMDiff 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Model n) ∞
        (fun w : Fin n → ℂ => ((w,a) : Model n)) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
    have hcoord := hpair.contMDiffAt.comp x (hc.comp x hf)
    have ht : ((NormalCrossingDeformation.fibreChart D a z z), a) ∈ (D.charts z.val).target :=
      (NormalCrossingDeformation.fibreChart D a z).map_source hz
    have hi := (D.charts z.val).symm.contMDiffOn.contMDiffAt
      ((D.charts z.val).open_target.mem_nhds ht)
    have hs := hi.comp x hcoord
    refine hs.congr_of_eventuallyEq ?_
    have hev := hf.continuousAt ((NormalCrossingDeformation.fibreChart D a z).open_source.mem_nhds hz)
    filter_upwards [hev] with y hy
    change (f y).val = (D.charts z.val).symm ((D.charts z.val (f y).val).1, a)
    have he : ((D.charts z.val (f y).val).1,a) = D.charts z.val (f y).val :=
      Prod.ext rfl ((D.parameter_chart z.val (f y).val hy).symm.trans (f y).property).symm
    rw [he]
    exact ((D.charts z.val).left_inv hy).symm
  · intro hf
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hf.continuousAt, ?_⟩
    have hs : (D.charts (f x).val).source ∈ 𝓝 ((f x).val) :=
      (D.charts (f x).val).open_source.mem_nhds (D.centered _)
    have hfst : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,Fin n → ℂ) ∞ (Prod.fst : Model n → Fin n → ℂ) :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    exact hfst.contMDiffAt.comp x (((D.charts (f x).val).contMDiffOn.contMDiffAt hs).comp x hf)

@[instance_reducible]
private def canonicalJointCharts {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose

private def canonicalFamily {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    NormalCrossingDeformation.Family (g+1) (JointOpen P C ρ hρ ε) :=
  letI := canonicalJointCharts P C ρ hρ ε A
  familyOfCharts (fun x => (jointHeightParameter P C ρ hρ ε x.val).2.val)
    (fun x => (jointHeightParameter P C ρ hρ ε x.val).1.val)
    (A.coherent_joint P C ρ hρ ε).choose_spec.2.2

private theorem canonicalFamily_manifold {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose_spec.1

private theorem canonicalProjection_local {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    letI : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
        (ToricTube P.fan P.heightOne ρ ×
          (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) := prodChartedSpace _ _ _ _
    letI := canonicalJointCharts P C ρ hρ ε A
    IsLocalDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (jointProjection P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose_spec.2.1

private theorem canonicalProjection_open {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) : IsOpenQuotientMap (jointProjection P C ρ hρ ε) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
      (ToricTube P.fan P.heightOne ρ ×
        (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) := prodChartedSpace _ _ _ _
  let _ := canonicalJointCharts P C ρ hρ ε A
  have hq := canonicalProjection_local P C ρ hρ ε A
  exact ⟨jointProjection_surjective P C ρ hρ ε, hq.contMDiff.continuous, hq.isLocalHomeomorph.isOpenMap⟩

private def filledFibreHomeomorph {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    letI := canonicalJointCharts P C ρ hρ ε A
    Filled P (scaledCorrection C a) ρ hρ ≃ₜ
      NormalCrossingDeformation.Fibre (canonicalFamily P C ρ hρ ε A) a :=
  fibreHomeomorph P C ρ hρ ε (canonicalProjection_open P C ρ hρ ε A) a ha

private theorem filledFibreHomeomorph_mk {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε))
    (x : ToricTube P.fan P.heightOne ρ) :
    (filledFibreHomeomorph P C ρ hρ ε A a ha (filledMk P (scaledCorrection C a) ρ hρ x)).val =
      jointProjection P C ρ hρ ε (x, ⟨a, ha⟩) := rfl

private theorem filledFibreHomeomorph_smooth {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    letI := canonicalJointCharts P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    let e := filledFibreHomeomorph P C ρ hρ ε A a ha
    Smooth (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts (fibreChartedSpace D a) e ∧
    Smooth (fibreChartedSpace D a) (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts e.symm := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let D := canonicalFamily P C ρ hρ ε A
  let e := filledFibreHomeomorph P C ρ hρ ε A a ha
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩
  let ap : U := ⟨a,ha⟩
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  have : IsManifold 𝓘(ℝ,Fin (g+1) → ℂ) ∞ (ToricTube P.fan P.heightOne ρ) :=
    ComplexManifold.induced_real_isManifold
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (ToricTube P.fan P.heightOne ρ × U) :=
    prodChartedSpace _ _ _ _
  let _ := (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts
  have := (A.atlas a (Set.Ioo_subset_Icc_self ha)).manifold
  have : IsManifold 𝓘(ℝ,Fin (g+1) → ℂ) ∞ (Filled P (scaledCorrection C a) ρ hρ) :=
    ComplexManifold.induced_real_isManifold
  have := canonicalFamily_manifold P C ρ hρ ε A
  have := A.joint_hausdorff
  have := A.joint_countable
  have := fibre_manifold D a
  have hq := canonicalProjection_local P C ρ hρ ε A
  have hqf := A.quotient_local a (Set.Ioo_subset_Icc_self ha)
  have hqfr : ContMDiff 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,Fin (g+1) → ℂ) ∞
      (filledMk P (scaledCorrection C a) ρ hρ) := fun x =>
    ComplexManifold.contMDiffAt_real_of_holomorphic (hqf.contMDiff x)
  constructor
  · intro z
    apply (contMDiffAt_fibre_iff D a).mpr
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    let L := (hqf x).localInverse
    have hL := ComplexManifold.contMDiffAt_real_of_holomorphic (hqf x).localInverse_contMDiffAt
    have hp : ContMDiffAt 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞
        (fun y => ((L y, ap) : ToricTube P.fan P.heightOne ρ × U))
        (filledMk P (scaledCorrection C a) ρ hρ x) := by
      rw [modelWithCornersSelf_prod]
      exact hL.prodMk contMDiffAt_const
    have hcomp := hq.contMDiff.contMDiffAt.comp _ hp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(hqf x).localInverse_eventuallyEq_right] with y hy
    change (e y).val = jointProjection P C ρ hρ ε (L y, ap)
    calc
      (e y).val = (e (filledMk P (scaledCorrection C a) ρ hρ (L y))).val :=
        congrArg (fun v => (e v).val) hy.symm
      _ = _ := filledFibreHomeomorph_mk P C ρ hρ ε A a ha (L y)
  · intro z
    obtain ⟨x, hx⟩ := Quotient.mk_surjective (e.symm z)
    change filledMk P (scaledCorrection C a) ρ hρ x = e.symm z at hx
    have hz : jointProjection P C ρ hρ ε (x,ap) = z.val := by
      rw [← filledFibreHomeomorph_mk P C ρ hρ ε A a ha x]
      change (e (filledMk P (scaledCorrection C a) ρ hρ x)).val = z.val
      rw [hx, e.apply_symm_apply]
    let L := (hq (x,ap)).localInverse
    have hL : ContMDiffAt 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞ L z.val := by
      rw [← hz]
      exact (hq (x,ap)).localInverse_contMDiffAt
    have hv : ContMDiffAt 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞
        (Subtype.val : Fibre D a → JointOpen P C ρ hρ ε) z :=
      (contMDiffAt_fibre_iff D a).mp contMDiffAt_id
    have hfst : ContMDiff 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ,Fin (g+1) → ℂ) ∞
        (Prod.fst : ToricTube P.fan P.heightOne ρ × U → ToricTube P.fan P.heightOne ρ) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hcomp := hqfr.contMDiffAt.comp z (hfst.contMDiffAt.comp z (hL.comp z hv))
    refine hcomp.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 z.val, jointProjection P C ρ hρ ε (L y) = y := by
      rw [← hz]
      exact (hq (x,ap)).localInverse_eventuallyEq_right
    filter_upwards [hv.continuousAt hev] with y hy
    change e.symm y = filledMk P (scaledCorrection C a) ρ hρ (L y.val).1
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [filledFibreHomeomorph_mk P C ρ hρ ε A a ha]
    have hp : (L y.val).2.val = a := by
      have ht := congrArg (fun v => (jointHeightParameter P C ρ hρ ε v.val).2.val) hy
      exact ht.trans y.property
    have hpa : (L y.val).2 = ap := Subtype.ext hp
    exact hy.symm.trans (congrArg (jointProjection P C ρ hρ ε) (Prod.ext rfl hpa))

private theorem canonicalFamily_compact {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (hε : 0 < ε) (A : FillingData P C ρ hρ ε)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ Metric.ball 0 ρ) :
    letI := canonicalJointCharts P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    IsCompact {x : JointOpen P C ρ hρ ε | D.parameter x ∈ Set.Icc 0 1 ∧ D.height x ∈ K} := by
  have hball : IsCompact (Subtype.val ⁻¹' K : Set (Metric.ball (0:ℂ) ρ)) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' (Subtype.val ⁻¹' K : Set (Metric.ball (0:ℂ) ρ)) = K := by
      ext q
      constructor
      · rintro ⟨y,hy,rfl⟩; exact hy
      · intro hq; exact ⟨⟨q,hKρ hq⟩,hq,rfl⟩
    rwa [he]
  let L : Set (Set.Icc (-ε) (1+ε)) := {a | a.val ∈ Set.Icc (0:ℝ) 1}
  have hL : IsCompact L := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have hp := A.joint_proper.isCompact_preimage (hball.prod hL)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val ''
      {x : JointOpen P C ρ hρ ε |
        (jointHeightParameter P C ρ hρ ε x.val).2.val ∈ Set.Icc 0 1 ∧
        (jointHeightParameter P C ρ hρ ε x.val).1.val ∈ K} =
      jointHeightParameter P C ρ hρ ε ⁻¹' ((Subtype.val ⁻¹' K) ×ˢ L) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.2,hy.1⟩
    · intro hx
      have ha : (jointHeightParameter P C ρ hρ ε x).2.val ∈ Set.Ioo (-ε) (1+ε) :=
        ⟨lt_of_lt_of_le (by linarith) hx.2.1, lt_of_le_of_lt hx.2.2 (by linarith)⟩
      exact ⟨⟨x,ha⟩,⟨hx.2,hx.1⟩,rfl⟩
  change IsCompact (Subtype.val '' {x : JointOpen P C ρ hρ ε |
    (jointHeightParameter P C ρ hρ ε x.val).2.val ∈ Set.Icc 0 1 ∧
    (jointHeightParameter P C ρ hρ ε x.val).1.val ∈ K})
  rw [he]
  exact hp

private theorem filledFibreHomeomorph_height {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε))
    (x : Filled P (scaledCorrection C a) ρ hρ) :
    letI := canonicalJointCharts P C ρ hρ ε A
    (canonicalFamily P C ρ hρ ε A).height (filledFibreHomeomorph P C ρ hρ ε A a ha x).val =
      (filledHeight P (scaledCorrection C a) ρ hρ x).val := by
  refine Quotient.inductionOn x fun y => ?_
  rfl

private theorem normalCrossings_exists_crossing {d : ℕ} {X : Type u} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (h : X → ℂ) (hA : NormalCrossings A h) :
    ∀ x, h x = 0 → ∃ k, CrossingAt A h x k := by
  intro x hx
  obtain ⟨φ,hxφ,k,hk,hkd,hφ,hφi,hz,hh⟩ := hA x hx
  exact ⟨k,hk,hkd,φ,hxφ,hφ,hφi,hz,hh⟩

private theorem endpoint_comparison {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (hε : 0 < ε) (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    letI := canonicalFamily_manifold P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    ∀ (V : (x : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ,Model (g+1)) x),
      ContMDiff 𝓘(ℝ,Model (g+1)) 𝓘(ℝ,Model (g+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,Model (g+1)) (JointOpen P C ρ hρ ε))) →
      (∀ x, mfderiv 𝓘(ℝ,Model (g+1)) 𝓘(ℝ) D.parameter x (V x) = 1) →
      (∀ x, mfderiv 𝓘(ℝ,Model (g+1)) 𝓘(ℝ,ℂ) D.height x (V x) = 0) →
      TangentToBranches D V →
      ∀ (W : (x : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ,Model (g+1)) x) (B : Set ℂ),
      (∀ x, D.height x ∈ B → V x = W x) →
      ∃ F : Filled P (scaledCorrection C 0) ρ hρ ≃ₜ Filled P (scaledCorrection C 1) ρ hρ,
        Smooth (A.atlas 0 (by constructor <;> linarith)).charts
          (A.atlas 1 (by constructor <;> linarith)).charts F ∧
        Smooth (A.atlas 1 (by constructor <;> linarith)).charts
          (A.atlas 0 (by constructor <;> linarith)).charts F.symm ∧
        (∀ x, (filledHeight P (scaledCorrection C 1) ρ hρ (F x)).val =
          (filledHeight P (scaledCorrection C 0) ρ hρ x).val) ∧
        (∀ x k, CrossingAt (A.atlas 0 (by constructor <;> linarith))
            (fun y => (filledHeight P (scaledCorrection C 0) ρ hρ y).val) x k ↔
          CrossingAt (A.atlas 1 (by constructor <;> linarith))
            (fun y => (filledHeight P (scaledCorrection C 1) ρ hρ y).val) (F x) k) ∧
        ∀ x, ∃ (γ : ℝ → JointOpen P C ρ hρ ε) (η : ℝ), 0 < η ∧
          γ 0 = (filledFibreHomeomorph P C ρ hρ ε A 0 (by constructor <;> linarith) x).val ∧
          γ 1 = (filledFibreHomeomorph P C ρ hρ ε A 1 (by constructor <;> linarith) (F x)).val ∧
          IsMIntegralCurveOn γ V (Set.Ioo (-η) (1 + η)) ∧
          (D.height (γ 0) ∈ B → IsMIntegralCurveOn γ W (Set.Icc 0 1)) := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let _ := canonicalFamily_manifold P C ρ hρ ε A
  dsimp only
  let D := canonicalFamily P C ρ hρ ε A
  intro V hV hpV hhV htan W B hVW
  have := canonicalFamily_manifold P C ρ hρ ε A
  have := A.joint_hausdorff
  have := A.joint_countable
  have h0 : (0:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  have h1 : (1:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  have hI : Set.Icc (0:ℝ) 1 ⊆ Set.Ioo (-ε) (1+ε) := by
    intro t ht
    exact ⟨lt_of_lt_of_le h0.1 ht.1, lt_of_le_of_lt ht.2 h1.2⟩
  have hpar : Set.range D.parameter ⊆ Set.Ioo (-ε) (1+ε) := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hhρ : ∀ x, ‖D.height x‖ < ρ := fun x =>
    mem_ball_zero_iff.mp (jointHeightParameter P C ρ hρ ε x.val).1.property
  obtain ⟨G,hGh,hGγ⟩ := endpoint_transport D (Set.Ioo (-ε) (1+ε)) isOpen_Ioo hI hpar
    ρ A.positive hhρ (canonicalFamily_compact P C ρ hρ ε hε A)
    V hV hpV hhV htan W B hVW
  let e0 := filledFibreHomeomorph P C ρ hρ ε A 0 h0
  let e1 := filledFibreHomeomorph P C ρ hρ ε A 1 h1
  let F := (e0.trans G.toHomeomorph).trans e1.symm
  have he0 := filledFibreHomeomorph_smooth P C ρ hρ ε A 0 h0
  have he1 := filledFibreHomeomorph_smooth P C ρ hρ ε A 1 h1
  let _ := (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts
  let _ := (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts
  have hFs : Smooth (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts
      (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts F :=
    he1.2.comp (G.contMDiff.comp he0.1)
  have hFis : Smooth (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts
      (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts F.symm :=
    he0.2.comp (G.symm.contMDiff.comp he1.1)
  have hheight (x) : (filledHeight P (scaledCorrection C 1) ρ hρ (F x)).val =
      (filledHeight P (scaledCorrection C 0) ρ hρ x).val := by
    rw [← filledFibreHomeomorph_height P C ρ hρ ε A 1 h1]
    change D.height (e1 (e1.symm (G (e0 x)))).val = _
    rw [e1.apply_symm_apply, hGh]
    exact filledFibreHomeomorph_height P C ρ hρ ε A 0 h0 x
  refine ⟨F,hFs,hFis,hheight,?_,?_⟩
  · intro x k
    constructor
    · exact crossing_preserved _ _ _ _ F hFs hFis hheight
        (normalCrossings_exists_crossing _ _ (A.normal_crossings 1 (Set.Ioo_subset_Icc_self h1))) x
    · intro hx
      have hhi : ∀ y, (filledHeight P (scaledCorrection C 0) ρ hρ (F.symm y)).val =
          (filledHeight P (scaledCorrection C 1) ρ hρ y).val := fun y => by
        rw [← hheight (F.symm y), F.apply_symm_apply]
      have ht := crossing_preserved _ _ _ _ F.symm hFis hFs hhi
        (normalCrossings_exists_crossing _ _ (A.normal_crossings 0 (Set.Ioo_subset_Icc_self h0))) (F x) hx
      simpa only [F.symm_apply_apply] using ht
  · intro x
    obtain ⟨γ,η,hη,hγ0,hγ1,hγ,_,hγW,_⟩ := hGγ (e0 x)
    refine ⟨γ,η,hη,hγ0,?_,hγ,?_⟩
    · change γ 1 = (e1 (e1.symm (G (e0 x)))).val
      rw [e1.apply_symm_apply]
      exact hγ1
    · rw [hγ0]
      exact hγW

section AnnularField
open scoped Matrix.Norms.Elementwise

private theorem matrix_inverse_smooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) :
    ContDiffAt ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹) A := by
  have hd : ContDiff ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B.det) := by
    simp only [Matrix.det_apply]
    fun_prop
  have ha : ContDiff ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B.adjugate) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    apply ContDiff.sum
    intro σ hσ
    apply ContDiff.const_smul
    apply contDiff_prod
    intro k hk
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiff_const
    · fun_prop
  have hh := (hd.contDiffAt.inv hA.ne_zero).smul ha.contDiffAt
  convert! hh using 1
  ext B i j
  simp [Matrix.inv_def]

private def varyingDrift {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ℂ × ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  -Real.log ‖p.1‖ • B.map (Int.cast : ℤ → ℝ) +
    (2*Real.pi*p.2) • (C.value p.1).map Complex.im

private theorem varyingDrift_eq {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) (q : ℂ) :
    varyingDrift P.block C (q,a) = cuspDrift (restrictedPeriods P C ρ hρ ε A a ha) q := by
  ext i j
  simp [varyingDrift, cuspDrift, restrictedPeriods, Matrix.map_apply,
    Matrix.smul_apply, Matrix.add_apply, Complex.mul_im]
  ring

private theorem varyingDrift_smooth {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ℂ × ℝ) (hp : p.1 ≠ 0) (hq : ‖p.1‖ < C.radius) :
    ContDiffAt ℝ ∞ (varyingDrift B C) p := by
  have hc : ∀ i j, ContDiffAt ℝ ∞ (fun z : ℂ => C.value z i j) p.1 := by
    intro i j
    exact (C.holomorphic i j _ (mem_ball_zero_iff.mpr hq)).contDiffAt.restrict_scalars ℝ
  have hl : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.log ‖p.1‖) p :=
    (contDiffAt_fst.norm ℂ hp).log (norm_ne_zero_iff.mpr hp)
  unfold varyingDrift
  refine (hl.neg.smul contDiffAt_const).add ?_
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (2*Real.pi*p.2)*(C.value p.1 i j).im) p
  apply ContDiffAt.mul
  · fun_prop
  · exact Complex.imCLM.contDiff.contDiffAt.comp p ((hc i j).comp p contDiffAt_fst)

private def annularCoordinate {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ((Fin g → ℂ) × ℂ) × ℝ) : Fin g → ℝ :=
  (varyingDrift B C (p.1.2,p.2))⁻¹.mulVec (fun j => Real.log ‖p.1.1 j‖)

private theorem annularCoordinate_smooth {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε)
    (p : ((Fin g → ℂ) × ℂ) × ℝ)
    (hu : ∀ j, p.1.1 j ≠ 0) (hq : 0 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ)
    (ha : p.2 ∈ Set.Icc (-ε) (1+ε)) :
    ContDiffAt ℝ ∞ (annularCoordinate P.block C) p := by
  have hD : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ =>
      varyingDrift P.block C (p.1.2,p.2)) p :=
    (varyingDrift_smooth P.block C (p.1.2,p.2) (norm_pos_iff.mp hq.1) (hq.2.trans_le hρ)).comp p
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hunit : IsUnit (varyingDrift P.block C (p.1.2,p.2)).det := by
    rw [varyingDrift_eq P C ρ hρ ε A p.2 ha]
    exact cuspDrift_unit _ _ hq.1 hq.2
  have hi := (matrix_inverse_smooth _ hunit).comp p hD
  have hl : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ =>
      fun j => Real.log ‖p.1.1 j‖) p := by
    apply contDiffAt_pi.mpr
    intro j
    have hf : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => p.1.1 j) p := by fun_prop
    exact (hf.norm ℂ (hu j)).log (norm_ne_zero_iff.mpr (hu j))
  unfold annularCoordinate Matrix.mulVec dotProduct
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j hj
  exact (((contDiffAt_pi.mp (contDiffAt_pi.mp hi i)) j).mul (contDiffAt_pi.mp hl j))

private def annularVelocity {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ((Fin g → ℂ) × ℂ) × ℝ) : ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => -(2*Real.pi*Complex.I) * p.1.1 j *
    (C.value p.1.2).mulVec (fun i => (annularCoordinate B C p i : ℂ)) j,0),1)

private theorem annularVelocity_smooth {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε)
    (p : ((Fin g → ℂ) × ℂ) × ℝ)
    (hu : ∀ j, p.1.1 j ≠ 0) (hq : 0 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ)
    (ha : p.2 ∈ Set.Icc (-ε) (1+ε)) :
    ContDiffAt ℝ ∞ (annularVelocity P.block C) p := by
  have hc := annularCoordinate_smooth P C ρ hρ ε A p hu hq ha
  have hC (i j) : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => C.value p.1.2 i j) p :=
    ((C.holomorphic i j _ (mem_ball_zero_iff.mpr (hq.2.trans_le hρ))).contDiffAt.restrict_scalars ℝ).comp p
      contDiffAt_fst.snd
  unfold annularVelocity
  refine (ContDiffAt.prodMk ?_ contDiffAt_const).prodMk contDiffAt_const
  apply contDiffAt_pi.mpr
  intro j
  apply ContDiffAt.mul
  · fun_prop
  · unfold Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro i hi
    exact (hC j i).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.mp hc i))

private def realCoverPoint {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (a : ℝ) (ζ : ℂ) (n m : Fin g → ℝ) :
    ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => Complex.exp (2*Real.pi*Complex.I*((n j:ℂ)+
    (periodMatrix B C a ζ).mulVec (fun i => (m i:ℂ)) j)),
    Complex.exp (2*Real.pi*Complex.I*ζ)),a)

private theorem realCover_log {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (a : ℝ) (ζ : ℂ) (n m : Fin g → ℝ) :
    (fun j => Real.log ‖(realCoverPoint B C a ζ n m).1.1 j‖) =
      -(varyingDrift B C (Complex.exp (2*Real.pi*Complex.I*ζ),a)).mulVec m := by
  have hq : Real.log ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = -(2*Real.pi)*ζ.im := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  ext j
  simp only [realCoverPoint, Complex.norm_exp, Real.log_exp, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    sub_zero, zero_sub]
  simp only [varyingDrift, hq, Matrix.mulVec, dotProduct, Pi.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    periodMatrix, Complex.im_sum, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, zero_mul, add_zero, zero_add]
  norm_num
  rw [Finset.mul_sum]
  congr 1
  funext i
  ring

private theorem annularCoordinate_realCover {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    annularCoordinate P.block C (realCoverPoint P.block C a ζ n m) = -m := by
  have hu : IsUnit (varyingDrift P.block C (Complex.exp (2*Real.pi*Complex.I*ζ),a)).det := by
    rw [varyingDrift_eq P C ρ hρ ε A a ha]
    exact cuspDrift_unit _ _ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hζ
  change (varyingDrift P.block C (Complex.exp (2*Real.pi*Complex.I*ζ),a))⁻¹.mulVec
    (fun j => Real.log ‖(realCoverPoint P.block C a ζ n m).1.1 j‖) = -m
  rw [realCover_log, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem realCover_derivative {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    HasDerivAt (fun a => realCoverPoint P.block C a ζ n m)
      (annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) a := by
  have hc := annularCoordinate_realCover P C ρ hρ ε A a ha ζ hζ n m
  have hfun : (fun i => (annularCoordinate P.block C (realCoverPoint P.block C a ζ n m) i : ℂ)) =
      -(fun i => (m i : ℂ)) := by rw [hc]; ext i; simp
  unfold annularVelocity
  rw [hfun, Matrix.mulVec_neg]
  have hu : HasDerivAt (fun a : ℝ => (realCoverPoint P.block C a ζ n m).1.1)
      (fun j => -(2*Real.pi*Complex.I) * (realCoverPoint P.block C a ζ n m).1.1 j *
        (-(C.value (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec (fun i => (m i:ℂ)) j)) a := by
    apply hasDerivAt_pi.mpr
    intro j
    have hP : HasDerivAt (fun a : ℝ => (periodMatrix P.block C a ζ).mulVec (fun i => (m i:ℂ)) j)
        ((C.value (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec (fun i => (m i:ℂ)) j) a := by
      simp only [periodMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      convert! (hasDerivAt_const a _).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const _) using 1
      simp
    have he := (((hasDerivAt_const a (n j:ℂ)).add hP).const_mul (2*Real.pi*Complex.I)).cexp
    convert! he using 1
    simp only [zero_add, realCoverPoint, Pi.add_apply]
    ring
  exact (hu.prodMk (hasDerivAt_const a _)).prodMk (hasDerivAt_id a)

private def toricTransport {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (ρ : ℝ) (a b : ℝ) (p : ToricOpen g ρ) : ToricOpen g ρ :=
  ⟨((fun j => p.val.1 j * Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
    (C.value p.val.2).mulVec (fun i => (annularCoordinate B C (p.val,a) i:ℂ)) j)),p.val.2),
    ⟨fun j => mul_ne_zero (p.property.1 j) (Complex.exp_ne_zero _),p.property.2⟩⟩

private theorem annularCoordinate_eq {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (p : ToricOpen g ρ) :
    annularCoordinate P.block C (p.val,a) =
      cuspToricCoordinate (restrictedPeriods P C ρ hρ ε A a ha) p := by
  unfold annularCoordinate cuspToricCoordinate
  rw [varyingDrift_eq P C ρ hρ ε A a ha]

private theorem toricTransport_covariant {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a b : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (hb : b ∈ Set.Icc (-ε) (1+ε))
    (ℓ : Multiplicative (Fin g → ℤ)) (p : ToricOpen g ρ) :
    toricTransport P.block C ρ a b (@SMul.smul _ _
      (cuspToricAction (restrictedPeriods P C ρ hρ ε A a ha)).toSMul ℓ p) =
    @SMul.smul _ _ (cuspToricAction (restrictedPeriods P C ρ hρ ε A b hb)).toSMul ℓ
      (toricTransport P.block C ρ a b p) := by
  let Da := restrictedPeriods P C ρ hρ ε A a ha
  let Db := restrictedPeriods P C ρ hρ ε A b hb
  let pa := @SMul.smul _ _ (cuspToricAction Da).toSMul ℓ p
  have hc : annularCoordinate P.block C (pa.val,a) =
      annularCoordinate P.block C (p.val,a) + (fun j => (ℓ.toAdd j:ℝ)) := by
    rw [annularCoordinate_eq P C ρ hρ ε A a ha pa,
      annularCoordinate_eq P C ρ hρ ε A a ha p]
    exact cuspToricCoordinate_smul Da ℓ.toAdd p
  have he : (fun j => (annularCoordinate P.block C (pa.val,a) j:ℂ)) =
      (fun j => (annularCoordinate P.block C (p.val,a) j:ℂ)) +
        (fun j => (ℓ.toAdd j:ℂ)) := by ext j; rw [hc]; simp
  apply Subtype.ext
  apply Prod.ext
  · funext j
    change (p.val.1 j * p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j) * cuspUnit Da ℓ.toAdd p.val.2 j) *
      Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (pa.val,a) i:ℂ)) j) =
      (p.val.1 j * Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j)) *
        p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j) * cuspUnit Db ℓ.toAdd p.val.2 j
    rw [he, Matrix.mulVec_add]
    simp only [cuspUnit, Da, Db, restrictedPeriods, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply, Complex.ofReal_sub]
    have hex : -(2*Real.pi*Complex.I) * (a:ℂ) *
        (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j +
        -(2*Real.pi*Complex.I) * ((b:ℂ)-a) *
          ((C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j +
          (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j) =
      -(2*Real.pi*Complex.I) * ((b:ℂ)-a) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j +
        -(2*Real.pi*Complex.I) * (b:ℂ) * (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j := by ring
    have hx := congrArg Complex.exp hex
    simp only [Complex.exp_add, neg_mul] at hx ⊢
    convert! congrArg (fun z => (p.val.1 j * p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j)) * z) hx using 1 <;> ring_nf
  · rfl

end AnnularField
/-- A vector field on an open subset of a vector space which is invariant under the identifications
made by a map with smooth local sections descends to a smooth field on the image. -/
private theorem descend_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    (q : E → Y) (O : Set E) (hO : IsOpen O)
    (hq : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ q x)
    (hσ : ∀ x ∈ O, ∃ σ : Y → E, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ σ (q x) ∧
      ∀ᶠ y in 𝓝 (q x), σ y ∈ O ∧ q (σ y) = y)
    (V : E → E) (hV : ContDiffOn ℝ ∞ V O)
    (hinv : ∀ x ∈ O, ∀ x' ∈ O, q x = q x' →
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x (V x) : F) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x' (V x')) :
    ∃ W : (y : Y) → TangentSpace 𝓘(ℝ,F) y,
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F).tangent ∞
        (fun y => (⟨y,W y⟩ : TangentBundle 𝓘(ℝ,F) Y)) (q '' O) ∧
      ∀ x ∈ O, (W (q x) : F) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x (V x) := by
  classical
  have hr : ∀ y ∈ q '' O, ∃ x ∈ O, q x = y := fun y hy => hy
  choose! r hrO hrq using hr
  let W : (y : Y) → TangentSpace 𝓘(ℝ,F) y := fun y =>
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q (r y) (V (r y)) : F)
  have hW : ∀ x ∈ O, (W (q x) : F) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x (V x) := fun x hx =>
    hinv _ (hrO _ ⟨x,hx,rfl⟩) x hx (hrq _ ⟨x,hx,rfl⟩)
  refine ⟨W, ?_, hW⟩
  rintro _ ⟨x0, hx0, rfl⟩
  obtain ⟨σ, hσs, hσe⟩ := hσ x0 hx0
  have hqO : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ q O := fun x hx => (hq x hx).contMDiffWithinAt
  have hT := hqO.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn
  let S : Y → TangentBundle 𝓘(ℝ,E) E := fun y => ⟨σ y, V (σ y)⟩
  have hσ0 : σ (q x0) ∈ O := hσe.self_of_nhds.1
  have hVs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ,E) E)) (σ (q x0)) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hV.contDiffAt (hO.mem_nhds hσ0))
  have hS : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E).tangent ∞ S (q x0) := hVs.comp _ hσs
  have hTS : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F).tangent ∞
      (tangentMapWithin 𝓘(ℝ,E) 𝓘(ℝ,F) q O ∘ S) (q x0) := by
    have hmem : (Bundle.TotalSpace.proj ⁻¹' O : Set (TangentBundle 𝓘(ℝ,E) E)) ∈ 𝓝 (S (q x0)) :=
      (hO.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ,E)))).mem_nhds hσ0
    exact ((hT (S (q x0)) hσ0).contMDiffAt hmem).comp _ hS
  refine (hTS.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hσe] with y ⟨hyO, hyq⟩
  have hyim : y ∈ q '' O := ⟨σ y, hyO, hyq⟩
  have hmf : mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,F) q O (σ y) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q (σ y) :=
    mfderivWithin_of_isOpen hO hyO
  have hval : (W y : F) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q (σ y) (V (σ y)) :=
    hinv _ (hrO _ hyim) _ hyO ((hrq _ hyim).trans hyq.symm)
  refine Bundle.TotalSpace.ext hyq.symm ?_
  change HEq (W y) (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,F) q O (σ y) (V (σ y)))
  rw [hmf]
  exact heq_of_eq hval

/-- A map into an open subset given on a neighbourhood by a smooth map is smooth. -/
private theorem contMDiffAt_opens_dite {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (f : E → M) {w : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ f w) (S : Set E) (hS : S ∈ 𝓝 w)
    (hfS : ∀ x ∈ S, f x ∈ U) (u₀ : U) [DecidablePred (· ∈ S)] :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (fun x => if h : x ∈ S then (⟨f x, hfS x h⟩ : U) else u₀) w := by
  apply (ContMDiffAt.subtypeVal_comp_iff U _ w).mp
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [hS] with x hx
  simp only [Function.comp_apply, dif_pos hx]

/-- The dense-torus coordinates times the parameter. -/
private def torusParamSet (g : ℕ) (ρ ε : ℝ) : Set (((Fin g → ℂ) × ℂ) × ℝ) :=
  {w | w.1 ∈ (toricOpenSet g ρ : Set ((Fin g → ℂ) × ℂ)) ∧ w.2 ∈ Set.Ioo (-ε) (1+ε)}

private theorem isOpen_torusParamSet (g : ℕ) (ρ ε : ℝ) : IsOpen (torusParamSet g ρ ε) :=
  ((toricOpenSet g ρ).isOpen.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)

/-- The point of the joint quotient with dense-torus coordinates and parameter `w`. -/
private def torusProjection {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    (w : ((Fin g → ℂ) × ℂ) × ℝ) : JointOpen P C ρ hρ ε :=
  open Classical in
  if h : w ∈ torusParamSet g ρ ε then
    jointProjection P C ρ hρ ε (denseTorusPoint P ρ ⟨w.1, h.1⟩,
      (⟨w.2, h.2⟩ : (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)))
  else y₀

private theorem torusProjection_of_mem {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    {w : ((Fin g → ℂ) × ℂ) × ℝ} (h : w ∈ torusParamSet g ρ ε) :
    torusProjection P C ρ hρ ε y₀ w =
      jointProjection P C ρ hρ ε (denseTorusPoint P ρ ⟨w.1, h.1⟩,
        (⟨w.2, h.2⟩ : (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))) := by
  classical
  unfold torusProjection
  rw [dif_pos h]

private theorem torusProjection_height {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    {w : ((Fin g → ℂ) × ℂ) × ℝ} (h : w ∈ torusParamSet g ρ ε) :
    (jointHeightParameter P C ρ hρ ε (torusProjection P C ρ hρ ε y₀ w).val).1.val = w.1.2 ∧
    (jointHeightParameter P C ρ hρ ε (torusProjection P C ρ hρ ε y₀ w).val).2.val = w.2 := by
  rw [torusProjection_of_mem P C ρ hρ ε y₀ h]
  exact ⟨toricHeight_dense P ⟨w.1, h.1⟩, rfl⟩

private theorem torusProjection_smooth {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (y₀ : JointOpen P C ρ hρ ε)
    {w : ((Fin g → ℂ) × ℂ) × ℝ} (hw : w ∈ torusParamSet g ρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    ContMDiffAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (torusProjection P C ρ hρ ε y₀) w := by
  classical
  let _ := canonicalJointCharts P C ρ hρ ε A
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (ToricTube P.fan P.heightOne ρ × U) :=
    prodChartedSpace _ _ _ _
  have hO := isOpen_torusParamSet g ρ ε
  let ι₁ : ((Fin g → ℂ) × ℂ) × ℝ → ToricOpen g ρ := fun x =>
    if h : x ∈ torusParamSet g ρ ε then ⟨x.1, h.1⟩ else ⟨w.1, hw.1⟩
  let ι₂ : ((Fin g → ℂ) × ℂ) × ℝ → U := fun x =>
    if h : x ∈ torusParamSet g ρ ε then ⟨x.2, h.2⟩ else ⟨w.2, hw.2⟩
  have h₁ : ContMDiffAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin g → ℂ) × ℂ) ∞ ι₁ w :=
    contMDiffAt_opens_dite (toricOpenSet g ρ) Prod.fst contDiff_fst.contMDiff.contMDiffAt _ (hO.mem_nhds hw)
      (fun x hx => hx.1) _
  have h₂ : ContMDiffAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ) ∞ ι₂ w :=
    contMDiffAt_opens_dite U Prod.snd contDiff_snd.contMDiff.contMDiffAt _ (hO.mem_nhds hw) (fun x hx => hx.2) _
  have hd : ContMDiff 𝓘(ℝ, (Fin g → ℂ) × ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (denseTorusPoint P ρ) :=
    fun t => ComplexManifold.contMDiffAt_real_of_holomorphic
      ((denseTorusPoint_localBiholomorphic P ρ).contMDiff t)
  have hΔ : ContMDiffAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (fun x => (denseTorusPoint P ρ (ι₁ x), ι₂ x)) w := by
    rw [modelWithCornersSelf_prod]
    exact (hd.contMDiffAt.comp w h₁).prodMk h₂
  have hp := (canonicalProjection_local P C ρ hρ ε A).contMDiff.contMDiffAt.comp w hΔ
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hw] with x hx
  rw [torusProjection_of_mem P C ρ hρ ε y₀ hx]
  simp only [Function.comp_apply, ι₁, ι₂, dif_pos hx]

private theorem torusProjection_section {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (y₀ : JointOpen P C ρ hρ ε)
    {w : ((Fin g → ℂ) × ℂ) × ℝ} (hw : w ∈ torusParamSet g ρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    ∃ σ : JointOpen P C ρ hρ ε → ((Fin g → ℂ) × ℂ) × ℝ,
      ContMDiffAt 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) ∞ σ
        (torusProjection P C ρ hρ ε y₀ w) ∧
      ∀ᶠ y in 𝓝 (torusProjection P C ρ hρ ε y₀ w),
        σ y ∈ torusParamSet g ρ ε ∧ torusProjection P C ρ hρ ε y₀ (σ y) = y := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (ToricTube P.fan P.heightOne ρ × U) :=
    prodChartedSpace _ _ _ _
  let tw : ToricOpen g ρ := ⟨w.1, hw.1⟩
  let aw : U := ⟨w.2, hw.2⟩
  have hL := canonicalProjection_local P C ρ hρ ε A (denseTorusPoint P ρ tw, aw)
  have hD := denseTorusPoint_localBiholomorphic P ρ tw
  let L := hL.localInverse
  let Ld := hD.localInverse
  have hq : torusProjection P C ρ hρ ε y₀ w = jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw) :=
    torusProjection_of_mem P C ρ hρ ε y₀ hw
  have hL0 : L (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) =
      (denseTorusPoint P ρ tw, aw) := hL.localInverse_left_inv hL.localInverse_mem_target
  refine ⟨fun y => ((Ld (L y).1).val, (L y).2.val), ?_, ?_⟩
  · rw [hq]
    have hLs : ContMDiffAt 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ L
        (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) := hL.localInverse_contMDiffAt
    have hfst : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞
        (Prod.fst : ToricTube P.fan P.heightOne ρ × U → ToricTube P.fan P.heightOne ρ) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ) ∞
        (Prod.snd : ToricTube P.fan P.heightOne ρ × U → U) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_snd
    have hLd : ContMDiffAt 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, (Fin g → ℂ) × ℂ) ∞ Ld
        (L (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw))).1 := by
      rw [hL0]
      exact ComplexManifold.contMDiffAt_real_of_holomorphic hD.localInverse_contMDiffAt
    have hfL : ContMDiffAt 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (fun y => (L y).1)
        (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)) _ (hfst _) hLs
    have hsL : ContMDiffAt 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ) ∞ (fun y => (L y).2)
        (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)) _ (hsnd _) hLs
    have h1 := (contMDiff_subtype_val (U := toricOpenSet g ρ)).contMDiffAt.comp
      (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw))
      (hLd.comp (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) hfL)
    have h2 := (contMDiff_subtype_val (U := U)).contMDiffAt.comp
      (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) hsL
    exact h1.prodMk_space h2
  · rw [hq]
    have hsrc : ∀ᶠ y in 𝓝 (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)),
        y ∈ L.source := L.open_source.mem_nhds hL.localInverse_mem_source
    have hdsrc : ∀ᶠ y in 𝓝 (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)),
        (L y).1 ∈ Ld.source := by
      have hc : ContinuousAt (fun y => (L y).1)
          (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw)) :=
        continuous_fst.continuousAt.comp (hL.localInverse_contMDiffAt.continuousAt)
      apply hc
      change Ld.source ∈ 𝓝 (L (jointProjection P C ρ hρ ε (denseTorusPoint P ρ tw, aw))).1
      rw [hL0]
      exact Ld.open_source.mem_nhds hD.localInverse_mem_source
    filter_upwards [hsrc, hdsrc] with y hy hdy
    have hmem : ((Ld (L y).1).val, (L y).2.val) ∈ torusParamSet g ρ ε :=
      ⟨(Ld (L y).1).property, (L y).2.property⟩
    refine ⟨hmem, ?_⟩
    rw [torusProjection_of_mem P C ρ hρ ε y₀ hmem]
    have he : denseTorusPoint P ρ (Ld (L y).1) = (L y).1 := hD.localInverse_right_inv hdy
    change jointProjection P C ρ hρ ε (denseTorusPoint P ρ (Ld (L y).1), (L y).2) = y
    rw [he]
    exact hL.localInverse_right_inv hy

/-- The corrected action of `m` in dense-torus coordinates and parameter. -/
private def torusDeck {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g) (m : Fin g → ℤ)
    (w : ((Fin g → ℂ) × ℂ) × ℝ) : ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => w.1.1 j * w.1.2 ^ (B.mulVec m j) *
    Complex.exp (2*Real.pi*Complex.I*((scaledCorrection C w.2).value w.1.2).mulVec
      (fun i => (m i:ℂ)) j), w.1.2), w.2)

private theorem torusDeck_mem {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (m : Fin g → ℤ) {ρ ε : ℝ} {w : ((Fin g → ℂ) × ℂ) × ℝ} (hw : w ∈ torusParamSet g ρ ε) :
    torusDeck B C m w ∈ torusParamSet g ρ ε :=
  ⟨⟨fun j => mul_ne_zero (mul_ne_zero (hw.1.1 j)
      (zpow_ne_zero _ (norm_pos_iff.mp hw.1.2.1))) (Complex.exp_ne_zero _), hw.1.2⟩, hw.2⟩

private theorem torusProjection_deck {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    (m : Fin g → ℤ) {w : ((Fin g → ℂ) × ℂ) × ℝ} (hw : w ∈ torusParamSet g ρ ε) :
    torusProjection P C ρ hρ ε y₀ (torusDeck P.block C m w) = torusProjection P C ρ hρ ε y₀ w := by
  rw [torusProjection_of_mem P C ρ hρ ε y₀ hw,
    torusProjection_of_mem P C ρ hρ ε y₀ (torusDeck_mem P.block C m hw)]
  have hd := correctedAction_dense_formula P (scaledCorrection C w.2) ρ hρ m ⟨w.1, hw.1⟩
  let _ := jointAction P C ρ hρ ε
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨Multiplicative.ofAdd m, Prod.ext ?_ rfl⟩
  change correctedToricAction P.fan P.heightOne P.block P.shears ρ
    (correctionUnits (scaledCorrection C w.2) ρ hρ) m (denseTorusPoint P ρ ⟨w.1, hw.1⟩) = _
  exact hd

private theorem torusProjection_eq {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    {w w' : ((Fin g → ℂ) × ℂ) × ℝ} (hw : w ∈ torusParamSet g ρ ε)
    (hw' : w' ∈ torusParamSet g ρ ε)
    (h : torusProjection P C ρ hρ ε y₀ w = torusProjection P C ρ hρ ε y₀ w') :
    ∃ m : Fin g → ℤ, w = torusDeck P.block C m w' := by
  rw [torusProjection_of_mem P C ρ hρ ε y₀ hw, torusProjection_of_mem P C ρ hρ ε y₀ hw'] at h
  let _ := jointAction P C ρ hρ ε
  obtain ⟨γ, hγ⟩ := Quotient.exact (congrArg Subtype.val h)
  have ha : w'.2 = w.2 := congrArg (fun z => z.2.val) hγ
  have hd := correctedAction_dense_formula P (scaledCorrection C w'.2) ρ hρ
    (Multiplicative.toAdd γ) ⟨w'.1, hw'.1⟩
  have h1 : correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C w'.2) ρ hρ) (Multiplicative.toAdd γ)
        (denseTorusPoint P ρ ⟨w'.1, hw'.1⟩) = denseTorusPoint P ρ ⟨w.1, hw.1⟩ :=
    congrArg Prod.fst hγ
  have ht : denseTorusPoint P ρ ⟨w.1, hw.1⟩ = denseTorusPoint P ρ
      ⟨(torusDeck P.block C (Multiplicative.toAdd γ) w').1,
        (torusDeck_mem P.block C (Multiplicative.toAdd γ) hw').1⟩ :=
    h1.symm.trans hd
  have := congrArg Subtype.val (dense_injective P ρ ht)
  exact ⟨Multiplicative.toAdd γ, Prod.ext this ha.symm⟩

private theorem torusDeck_contDiffAt {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (m : Fin g → ℤ) {ρ ε : ℝ} (hρ : ρ ≤ C.radius) {w : ((Fin g → ℂ) × ℂ) × ℝ}
    (hw : w ∈ torusParamSet g ρ ε) : ContDiffAt ℝ ∞ (torusDeck B C m) w := by
  have hq : w.1.2 ≠ 0 := norm_pos_iff.mp hw.1.2.1
  have hC (i j) : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => C.value p.1.2 i j) w :=
    ((C.holomorphic i j _ (mem_ball_zero_iff.mpr (hw.1.2.2.trans_le hρ))).contDiffAt.restrict_scalars ℝ).comp w
      contDiffAt_fst.snd
  have hz (k : ℤ) : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => p.1.2 ^ k) w :=
    (((analyticAt_id (𝕜 := ℂ) (z := w.1.2)).zpow (n := k) hq).contDiffAt.restrict_scalars ℝ).comp w contDiffAt_fst.snd
  unfold torusDeck
  refine (ContDiffAt.prodMk ?_ contDiffAt_fst.snd).prodMk contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro j
  refine ((ContDiffAt.mul (by fun_prop) (hz _)).mul ?_)
  apply ContDiffAt.cexp
  apply ContDiffAt.mul contDiffAt_const
  unfold Matrix.mulVec dotProduct
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.mul _ contDiffAt_const
  change ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => (p.2:ℂ) * C.value p.1.2 j i) w
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w contDiffAt_snd).mul (hC j i)

/-- The transport of `w` along the annular velocity up to parameter `b`. -/
private def torusTransport {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (w : ((Fin g → ℂ) × ℂ) × ℝ) (b : ℝ) : ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => w.1.1 j * Complex.exp (-(2*Real.pi*Complex.I) * ((b-w.2:ℝ):ℂ) *
    (C.value w.1.2).mulVec (fun i => (annularCoordinate B C w i:ℂ)) j), w.1.2), b)

private theorem torusTransport_self {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (w : ((Fin g → ℂ) × ℂ) × ℝ) : torusTransport B C w w.2 = w := by
  simp [torusTransport]

private theorem torusTransport_deriv {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    (w : ((Fin g → ℂ) × ℂ) × ℝ) :
    HasDerivAt (torusTransport B C w) (annularVelocity B C w) w.2 := by
  unfold torusTransport annularVelocity
  refine (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)).prodMk (hasDerivAt_id _)
  apply hasDerivAt_pi.mpr
  intro j
  have hl : HasDerivAt (fun b : ℝ => ((b - w.2 : ℝ) : ℂ)) 1 w.2 :=
    ((hasDerivAt_id w.2).sub_const w.2).ofReal_comp
  have he := ((hl.const_mul (-(2*Real.pi*Complex.I))).mul_const
    ((C.value w.1.2).mulVec (fun i => (annularCoordinate B C w i:ℂ)) j)).cexp.const_mul (w.1.1 j)
  convert! he using 1
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  ring

private theorem torusDeck_eq_cusp {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (m : Fin g → ℤ)
    {x : ((Fin g → ℂ) × ℂ) × ℝ} (hx : x ∈ torusParamSet g ρ ε) :
    torusDeck P.block C m x =
      ((@SMul.smul _ _ (cuspToricAction (restrictedPeriods P C ρ hρ ε A x.2
        (Set.Ioo_subset_Icc_self hx.2))).toSMul (Multiplicative.ofAdd (-m))
          (⟨x.1, hx.1⟩ : ToricOpen g ρ)).val, x.2) := by
  refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl
  change x.1.1 j * x.1.2 ^ (P.block.mulVec m j) *
      Complex.exp (2*Real.pi*Complex.I*((scaledCorrection C x.2).value x.1.2).mulVec
        (fun i => (m i:ℂ)) j) =
    x.1.1 j * x.1.2 ^ ((-P.block).mulVec (-m) j) *
      cuspUnit (restrictedPeriods P C ρ hρ ε A x.2 (Set.Ioo_subset_Icc_self hx.2)) (-m) x.1.2 j
  have he : (fun i => ((-m) i : ℂ)) = -(fun i => (m i : ℂ)) := by funext i; simp
  simp only [cuspUnit, restrictedPeriods, scaledCorrection, Matrix.neg_mulVec, Matrix.mulVec_neg,
    neg_neg]
  rw [he, Matrix.mulVec_neg]
  simp only [Pi.neg_apply]
  congr 2
  ring

private theorem torusTransport_mem {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    {ρ ε : ℝ} {x : ((Fin g → ℂ) × ℂ) × ℝ} (hx : x ∈ torusParamSet g ρ ε) {b : ℝ}
    (hb : b ∈ Set.Ioo (-ε) (1+ε)) : torusTransport B C x b ∈ torusParamSet g ρ ε :=
  ⟨⟨fun j => mul_ne_zero (hx.1.1 j) (Complex.exp_ne_zero _), hx.1.2⟩, hb⟩

private theorem torusDeck_transport {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (m : Fin g → ℤ)
    {x : ((Fin g → ℂ) × ℂ) × ℝ} (hx : x ∈ torusParamSet g ρ ε) :
    (fun b => torusDeck P.block C m (torusTransport P.block C x b)) =ᶠ[𝓝 x.2]
      torusTransport P.block C (torusDeck P.block C m x) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx.2] with b hb
  have ha : x.2 ∈ Set.Icc (-ε) (1+ε) := Set.Ioo_subset_Icc_self hx.2
  have hb' : b ∈ Set.Icc (-ε) (1+ε) := Set.Ioo_subset_Icc_self hb
  have hcov := toricTransport_covariant P C ρ hρ ε A x.2 b ha hb'
    (Multiplicative.ofAdd (-m)) ⟨x.1, hx.1⟩
  rw [torusDeck_eq_cusp P C ρ hρ ε A m (torusTransport_mem P.block C hx hb),
    torusDeck_eq_cusp P C ρ hρ ε A m hx]
  refine Prod.ext ?_ rfl
  change (@SMul.smul _ _ (cuspToricAction (restrictedPeriods P C ρ hρ ε A b hb')).toSMul
      (Multiplicative.ofAdd (-m)) (toricTransport P.block C ρ x.2 b ⟨x.1, hx.1⟩)).val =
    (toricTransport P.block C ρ x.2 b (@SMul.smul _ _ (cuspToricAction
      (restrictedPeriods P C ρ hρ ε A x.2 ha)).toSMul (Multiplicative.ofAdd (-m)) ⟨x.1, hx.1⟩)).val
  rw [hcov]

private theorem torusDeck_velocity {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (m : Fin g → ℤ)
    {x : ((Fin g → ℂ) × ℂ) × ℝ} (hx : x ∈ torusParamSet g ρ ε) :
    fderiv ℝ (torusDeck P.block C m) x (annularVelocity P.block C x) =
      annularVelocity P.block C (torusDeck P.block C m x) := by
  have hd : HasFDerivAt (torusDeck P.block C m) (fderiv ℝ (torusDeck P.block C m) x)
      (torusTransport P.block C x x.2) := by
    rw [torusTransport_self]
    exact ((torusDeck_contDiffAt P.block C m hρ hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hd.comp_hasDerivAt x.2 (torusTransport_deriv P.block C x)).congr_of_eventuallyEq
    (torusDeck_transport P C ρ hρ ε A m hx).symm
  exact h1.unique (torusTransport_deriv P.block C (torusDeck P.block C m x))

private theorem torusProjection_velocity_deck {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (y₀ : JointOpen P C ρ hρ ε) (m : Fin g → ℤ)
    {x : ((Fin g → ℂ) × ℂ) × ℝ} (hx : x ∈ torusParamSet g ρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    (mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
        (torusProjection P C ρ hρ ε y₀) (torusDeck P.block C m x)
        (annularVelocity P.block C (torusDeck P.block C m x)) : (Fin (g+1) → ℂ) × ℝ) =
      mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
        (torusProjection P C ρ hρ ε y₀) x (annularVelocity P.block C x) := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  have hO := isOpen_torusParamSet g ρ ε
  have hqd : MDifferentiableAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
      (torusProjection P C ρ hρ ε y₀) (torusDeck P.block C m x) :=
    (torusProjection_smooth P C ρ hρ ε A y₀ (torusDeck_mem P.block C m hx)).mdifferentiableAt
      (by simp)
  have hdd : MDifferentiableAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ)
      (torusDeck P.block C m) x :=
    ((torusDeck_contDiffAt P.block C m hρ hx).differentiableAt (by simp)).mdifferentiableAt
  have hcomp := mfderiv_comp x hqd hdd
  have heq : torusProjection P C ρ hρ ε y₀ ∘ torusDeck P.block C m =ᶠ[𝓝 x]
      torusProjection P C ρ hρ ε y₀ := by
    filter_upwards [hO.mem_nhds hx] with z hz
    exact torusProjection_deck P C ρ hρ ε y₀ m hz
  rw [← heq.mfderiv_eq, hcomp, mfderiv_eq_fderiv]
  change _ = (mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
      (torusProjection P C ρ hρ ε y₀) (torusDeck P.block C m x))
    (fderiv ℝ (torusDeck P.block C m) x (annularVelocity P.block C x))
  rw [torusDeck_velocity P C ρ hρ ε A m hx]

private theorem torusProjection_surjective {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (y₀ : JointOpen P C ρ hρ ε)
    (y : JointOpen P C ρ hρ ε) (hy : (jointHeightParameter P C ρ hρ ε y.val).1.val ≠ 0) :
    ∃ w ∈ torusParamSet g ρ ε, torusProjection P C ρ hρ ε y₀ w = y := by
  obtain ⟨y, hya⟩ := y
  obtain ⟨⟨x, a⟩, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨t, rfl⟩ := exists_dense P x hy
  have hw : (t.val, a.val) ∈ torusParamSet g ρ ε := ⟨t.property, hya⟩
  refine ⟨(t.val, a.val), hw, ?_⟩
  rw [torusProjection_of_mem P C ρ hρ ε y₀ hw]
  rfl

/-- The annular velocity descends to a smooth field on the positive-height part of the joint
quotient, with parameter as time and constant height. -/
private theorem annular_field {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (y₀ : JointOpen P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    letI := canonicalFamily_manifold P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    ∃ W : (y : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ, Model (g+1)) y,
      ContMDiffOn 𝓘(ℝ, Model (g+1)) 𝓘(ℝ, Model (g+1)).tangent ∞
        (fun y => (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, Model (g+1)) (JointOpen P C ρ hρ ε)))
        (D.height ⁻¹' {q | q ≠ 0}) ∧
      (∀ y, D.height y ∈ {q : ℂ | q ≠ 0} →
        mfderiv 𝓘(ℝ, Model (g+1)) 𝓘(ℝ) D.parameter y (W y) = 1) ∧
      (∀ y, D.height y ∈ {q : ℂ | q ≠ 0} →
        mfderiv 𝓘(ℝ, Model (g+1)) 𝓘(ℝ, ℂ) D.height y (W y) = 0) ∧
      ∀ w ∈ torusParamSet g ρ ε, (W (torusProjection P C ρ hρ ε y₀ w) : Model (g+1)) =
        mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, Model (g+1))
          (torusProjection P C ρ hρ ε y₀) w (annularVelocity P.block C w) := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let _ := canonicalFamily_manifold P C ρ hρ ε A
  intro D
  have hO := isOpen_torusParamSet g ρ ε
  have hV : ContDiffOn ℝ ∞ (annularVelocity P.block C) (torusParamSet g ρ ε) := fun w hw =>
    (annularVelocity_smooth P C ρ hρ ε A w hw.1.1 ⟨hw.1.2.1, hw.1.2.2⟩
      (Set.Ioo_subset_Icc_self hw.2)).contDiffWithinAt
  obtain ⟨W, hW, hWq⟩ := descend_on (torusProjection P C ρ hρ ε y₀) (torusParamSet g ρ ε) hO
    (fun x hx => torusProjection_smooth P C ρ hρ ε A y₀ hx)
    (fun x hx => torusProjection_section P C ρ hρ ε A y₀ hx)
    (annularVelocity P.block C) hV (fun x hx x' hx' h => by
      obtain ⟨m, rfl⟩ := torusProjection_eq P C ρ hρ ε y₀ hx hx' h
      exact torusProjection_velocity_deck P C ρ hρ ε A y₀ m hx')
  have himage : D.height ⁻¹' {q | q ≠ 0} ⊆ torusProjection P C ρ hρ ε y₀ '' torusParamSet g ρ ε :=
    fun y hy => torusProjection_surjective P C ρ hρ ε y₀ y hy
  have hpar : ∀ w ∈ torusParamSet g ρ ε,
      D.parameter ∘ torusProjection P C ρ hρ ε y₀ =ᶠ[𝓝 w] (fun z => z.2) := by
    intro w hw
    filter_upwards [hO.mem_nhds hw] with z hz
    exact (torusProjection_height P C ρ hρ ε y₀ hz).2
  have hhgt : ∀ w ∈ torusParamSet g ρ ε,
      D.height ∘ torusProjection P C ρ hρ ε y₀ =ᶠ[𝓝 w] (fun z => z.1.2) := by
    intro w hw
    filter_upwards [hO.mem_nhds hw] with z hz
    exact (torusProjection_height P C ρ hρ ε y₀ hz).1
  have hqd : ∀ w ∈ torusParamSet g ρ ε, MDifferentiableAt 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ)
      𝓘(ℝ, Model (g+1)) (torusProjection P C ρ hρ ε y₀) w := fun w hw =>
    (torusProjection_smooth P C ρ hρ ε A y₀ hw).mdifferentiableAt (by simp)
  refine ⟨W, hW.mono himage, ?_, ?_, hWq⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := himage hy
    have hc := mfderiv_comp w ((D.parameter_smooth _).mdifferentiableAt (by simp)) (hqd w hw)
    rw [(hpar w hw).mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at hc
    have h1 := congrArg (fun L => L (annularVelocity P.block C w)) hc
    change (annularVelocity P.block C w).2 = _ at h1
    rw [hWq w hw]
    exact h1.symm
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := himage hy
    have hc := mfderiv_comp w ((D.height_smooth _).mdifferentiableAt (by simp)) (hqd w hw)
    rw [(hhgt w hw).mfderiv_eq, mfderiv_eq_fderiv,
      (hasFDerivAt_fst.snd : HasFDerivAt (fun z : ((Fin g → ℂ) × ℂ) × ℝ => z.1.2) _ w).fderiv]
      at hc
    have h1 := congrArg (fun L => L (annularVelocity P.block C w)) hc
    change (annularVelocity P.block C w).1.2 = _ at h1
    rw [hWq w hw]
    exact h1.symm

private theorem realCoverPoint_mem {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (C : Correction g)
    {ρ ε : ℝ} (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    realCoverPoint B C a ζ n m ∈ torusParamSet g ρ ε :=
  ⟨⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩, ha⟩

/-- On the positive-height part of the joint quotient, with its smooth structure induced from the
tube times the parameter interval, there is a smooth field with the parameter as time and constant
height whose integral curves are the curves `a ↦ e^{2πi(n + (ζB + aC(q))m)}` of fixed real period
coordinates `(n, m)` and fixed height `q = e^{2πiζ}`. -/
theorem realPeriod_field {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := (A.coherent_joint P C ρ hρ ε).choose
    haveI : IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε) :=
      (A.coherent_joint P C ρ hρ ε).choose_spec.1
    ∃ W : (y : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) y,
      ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ).tangent ∞
        (fun y => (⟨y, W y⟩ : TangentBundle 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε)))
        {y | (jointHeightParameter P C ρ hρ ε y.val).1.val ≠ 0} ∧
      (∀ y, (jointHeightParameter P C ρ hρ ε y.val).1.val ≠ 0 →
        mfderiv 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, ℝ)
          (fun y : JointOpen P C ρ hρ ε => (jointHeightParameter P C ρ hρ ε y.val).2.val) y (W y) = 1 ∧
        mfderiv 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, ℂ)
          (fun y : JointOpen P C ρ hρ ε => (jointHeightParameter P C ρ hρ ε y.val).1.val) y (W y) = 0) ∧
      ∀ (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ)
        (c : ℝ → JointOpen P C ρ hρ ε),
        (∀ a (ha : a ∈ Set.Ioo (-ε) (1+ε)), c a = jointProjection P C ρ hρ ε
          (denseTorusPoint P ρ ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
            ((n j:ℂ)+(periodMatrix P.block C a ζ).mulVec (fun i => (m i:ℂ)) j))),
            Complex.exp (2*Real.pi*Complex.I*ζ)),
            ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩⟩,
            ⟨a, ha⟩)) →
        IsMIntegralCurveOn c W (Set.Ioo (-ε) (1+ε)) := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let _ := canonicalFamily_manifold P C ρ hρ ε A
  by_cases hne : Nonempty (JointOpen P C ρ hρ ε)
  swap
  · refine ⟨fun y => (hne ⟨y⟩).elim, fun y _ => (hne ⟨y⟩).elim, fun y _ => (hne ⟨y⟩).elim, ?_⟩
    intro ζ hζ n m c _ t _
    exact (hne ⟨c t⟩).elim
  obtain ⟨y₀⟩ := hne
  obtain ⟨W, hW, hpW, hhW, hWq⟩ := annular_field P C ρ hρ ε A y₀
  refine ⟨W, hW, fun y hy => ⟨hpW y hy, hhW y hy⟩, ?_⟩
  intro ζ hζ n m c hc a ha
  have hmem := realCoverPoint_mem P.block C a ha ζ hζ n m
  have hq := ((torusProjection_smooth P C ρ hρ ε A y₀ hmem).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hrc := hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp
      (realCover_derivative P C ρ hρ ε A a (Set.Ioo_subset_Icc_self ha) ζ hζ n m))
  have hcomp := HasMFDerivAt.comp (f := fun a => realCoverPoint P.block C a ζ n m) a hq hrc
  have hceq : c =ᶠ[𝓝 a]
      (torusProjection P C ρ hρ ε y₀ ∘ fun a => realCoverPoint P.block C a ζ n m) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    rw [hc b hb, Function.comp_apply,
      torusProjection_of_mem P C ρ hρ ε y₀ (realCoverPoint_mem P.block C b hb ζ hζ n m)]
    rfl
  have hval : (W (c a) : Model (g+1)) = mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, Model (g+1))
      (torusProjection P C ρ hρ ε y₀) (realCoverPoint P.block C a ζ n m)
      (annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) := by
    rw [hceq.eq_of_nhds]
    exact hWq _ hmem
  refine HasMFDerivAt.hasMFDerivWithinAt ?_
  refine (hcomp.congr_of_eventuallyEq hceq).congr_mfderiv ?_
  ext
  change (mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, Model (g+1))
      (torusProjection P C ρ hρ ε y₀) (realCoverPoint P.block C a ζ n m))
      ((1:ℝ) • annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) =
    (1:ℝ) • (W (c a) : Model (g+1))
  rw [one_smul, one_smul, hval]

/-- The filled caps for the corrections `0` and `C` are diffeomorphic by a map preserving the
height and the crossing orders of the zero fibre which, over a prescribed compact annulus
`r ≤ |q| ≤ s` of positive height, preserves the real period coordinates. -/
theorem relative_filled_deformation {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (hε : 0 < ε) (A : FillingData P C ρ hρ ε)
    (r s : ℝ) (hr : 0 < r) (hrs : r < s) (hs : s < ρ) :
    ∃ D : Filled P (scaledCorrection C 0) ρ hρ ≃ₜ Filled P (scaledCorrection C 1) ρ hρ,
      Smooth (A.atlas 0 (by constructor <;> linarith)).charts
        (A.atlas 1 (by constructor <;> linarith)).charts D ∧
      Smooth (A.atlas 1 (by constructor <;> linarith)).charts
        (A.atlas 0 (by constructor <;> linarith)).charts D.symm ∧
      (∀ x, (filledHeight P (scaledCorrection C 1) ρ hρ (D x)).val=
        (filledHeight P (scaledCorrection C 0) ρ hρ x).val) ∧
      (∀ x k, CrossingAt (A.atlas 0 (by constructor <;> linarith))
          (fun y => (filledHeight P (scaledCorrection C 0) ρ hρ y).val) x k ↔
        CrossingAt (A.atlas 1 (by constructor <;> linarith))
          (fun y => (filledHeight P (scaledCorrection C 1) ρ hρ y).val) (D x) k) ∧
      ∀ (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ),
        ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ Set.Icc r s →
        ∀ n m : Fin g → ℝ,
          D (realPeriodPoint P C ρ hρ 0 ζ hζ n m)=realPeriodPoint P C ρ hρ 1 ζ hζ n m := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let _ := canonicalFamily_manifold P C ρ hρ ε A
  have := A.joint_hausdorff
  have := A.joint_countable
  let D := canonicalFamily P C ρ hρ ε A
  have hρ0 := A.positive
  have h0 : (0:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  have h1 : (1:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  -- a base point of the joint quotient
  have hp₀ : ((fun _ => (1:ℂ), ((ρ/2:ℝ):ℂ)), (0:ℝ)) ∈ torusParamSet g ρ ε := by
    refine ⟨⟨fun _ => one_ne_zero, ?_, ?_⟩, h0⟩ <;>
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ0)] <;> linarith
  let y₀ : JointOpen P C ρ hρ ε := jointProjection P C ρ hρ ε
    (denseTorusPoint P ρ ⟨_, hp₀.1⟩, ⟨0, h0⟩)
  obtain ⟨W, hW, hpW, hhW, hWq⟩ := annular_field P C ρ hρ ε A y₀
  have hann : {q : ℂ | r ≤ ‖q‖ ∧ ‖q‖ ≤ s} ⊆ {q : ℂ | q ≠ 0} := fun q hq =>
    norm_pos_iff.mp (hr.trans_le hq.1)
  obtain ⟨V, hV, hpV, hhV, htan, U, -, hAU, -, hVW⟩ := relative_field D r s hr hrs
    {q : ℂ | q ≠ 0} isOpen_ne (by simp) hann W hW hpW hhW
  obtain ⟨F, hF, hFi, hFh, hFc, hcurve⟩ :=
    endpoint_comparison P C ρ hρ ε hε A V hV hpV hhV htan W U hVW
  refine ⟨F, hF, hFi, hFh, hFc, ?_⟩
  intro ζ hζ hrsζ n m
  obtain ⟨γ, η, hη, hγ0, hγ1, hγ, -⟩ := hcurve (realPeriodPoint P C ρ hρ 0 ζ hζ n m)
  let c : ℝ → JointOpen P C ρ hρ ε := fun a =>
    torusProjection P C ρ hρ ε y₀ (realCoverPoint P.block C a ζ n m)
  have hc : IsMIntegralCurveOn c V (Set.Ioo (-ε) (1+ε)) := by
    intro a ha
    have hmem := realCoverPoint_mem P.block C a ha ζ hζ n m
    have hq := ((torusProjection_smooth P C ρ hρ ε A y₀ hmem).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hrc := hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp
        (realCover_derivative P C ρ hρ ε A a (Set.Ioo_subset_Icc_self ha) ζ hζ n m))
    have hcomp := HasMFDerivAt.comp (f := fun a => realCoverPoint P.block C a ζ n m) a hq hrc
    have hheight : D.height (c a) ∈ U := by
      apply hAU
      have := (torusProjection_height P C ρ hρ ε y₀ hmem).1
      change ‖(jointHeightParameter P C ρ hρ ε (c a).val).1.val‖ ∈ Set.Icc r s
      rw [this]
      exact hrsζ
    have hval : (V (c a) : Model (g+1)) = mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, Model (g+1))
        (torusProjection P C ρ hρ ε y₀) (realCoverPoint P.block C a ζ n m)
        (annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) :=
      (hVW _ hheight).trans (hWq _ hmem)
    refine HasMFDerivWithinAt.mono (HasMFDerivAt.hasMFDerivWithinAt ?_) (subset_univ _) |>.mono
      (subset_univ _)
    refine hcomp.congr_mfderiv ?_
    ext
    change (mfderiv 𝓘(ℝ, ((Fin g → ℂ) × ℂ) × ℝ) 𝓘(ℝ, Model (g+1))
        (torusProjection P C ρ hρ ε y₀) (realCoverPoint P.block C a ζ n m))
        ((1:ℝ) • annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) =
      (1:ℝ) • (V (c a) : Model (g+1))
    rw [one_smul, one_smul, hval]
  have hc0 : γ 0 = c 0 := by
    rw [hγ0]
    change _ = torusProjection P C ρ hρ ε y₀ (realCoverPoint P.block C 0 ζ n m)
    rw [torusProjection_of_mem P C ρ hρ ε y₀ (realCoverPoint_mem P.block C 0 h0 ζ hζ n m)]
    rfl
  have hδ : 0 < min η ε := lt_min hη hε
  have hγc := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (a := -min η ε) (b := 1 + min η ε) (t₀ := 0)
    ⟨by linarith, by linarith⟩ (hV.of_le (by simp))
    (hγ.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left η ε))
      (by linarith [min_le_left η ε])))
    (hc.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right η ε))
      (by linarith [min_le_right η ε]))) hc0
    (by constructor <;> linarith : (1 : ℝ) ∈ Ioo (-min η ε) (1 + min η ε))
  have he1 : (filledFibreHomeomorph P C ρ hρ ε A 1 h1 (F (realPeriodPoint P C ρ hρ 0 ζ hζ n m))).val =
      (filledFibreHomeomorph P C ρ hρ ε A 1 h1 (realPeriodPoint P C ρ hρ 1 ζ hζ n m)).val := by
    rw [← hγ1, hγc]
    change torusProjection P C ρ hρ ε y₀ (realCoverPoint P.block C 1 ζ n m) = _
    rw [torusProjection_of_mem P C ρ hρ ε y₀ (realCoverPoint_mem P.block C 1 h1 ζ hζ n m)]
    rfl
  exact (filledFibreHomeomorph P C ρ hρ ε A 1 h1).injective (Subtype.ext he1)

end ComplexGeometry.CuspFilling
end
