/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.TorsorSection

/-!
# A free affine quotient with no holomorphic section

Let `Λ = ℤ + ℤ i` (`squareLattice`). The group `ℤ²` acts freely and properly discontinuously on
`ℂ × (ℂ ⧸ Λ)` by `(m, n) • (z, [w]) = (z + m + i n, [w + n / 2])` (`squareAffineAction`). The
quotient (`SquareAffineQuotient`) is a compact complex surface, and `[z, w] ↦ [z]` is a proper
holomorphic submersion onto the torus `ℂ ⧸ Λ` all of whose fibres are tori; it has no
holomorphic section (`squareExample_properties`). A section would lift to an entire function
`f` with `f (z + 1) - f z ∈ Λ` and `f (z + i) - f z - 1/2 ∈ Λ`; then `f'` is doubly periodic,
hence constant by Liouville's theorem, and the real parts of the two lattice conditions are
incompatible (`no_entire_affine_lift`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- The square lattice `ℤ + ℤ i` of `ℂ`. -/
def squareLattice : Submodule ℤ ℂ := Submodule.span ℤ ({1, Complex.I} : Set ℂ)

/-- The square lattice is the integral span of the standard real basis of `ℂ`. -/
theorem squareLattice_eq_span_basis :
    squareLattice = Submodule.span ℤ (Set.range Complex.basisOneI) := by
  rw [Complex.coe_basisOneI, Matrix.range_cons_cons_empty]
  rfl

/-- The square lattice is discrete. -/
theorem squareLattice_discrete : DiscreteTopology squareLattice := by
  rw [squareLattice_eq_span_basis]
  infer_instance

/-- The square lattice spans `ℂ` over `ℝ`. -/
theorem squareLattice_full : letI := squareLattice_discrete; IsZLattice ℝ squareLattice := by
  let _ := squareLattice_discrete
  refine ⟨?_⟩
  rw [squareLattice_eq_span_basis, Submodule.span_span_of_tower]
  exact Complex.basisOneI.span_eq

attribute [local instance] squareLattice_discrete

/-- Membership in the square lattice: integral real and imaginary coordinates. -/
theorem mem_squareLattice_iff (x : ℂ) :
    x ∈ squareLattice ↔ ∃ m n : ℤ, (m : ℂ) + Complex.I * (n : ℂ) = x := by
  unfold squareLattice
  rw [Submodule.mem_span_pair]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm Complex.I]

/-- The lattice vector `m + i n`. -/
theorem lattice_vector_mem (m n : ℤ) : (m : ℂ) + Complex.I * (n : ℂ) ∈ squareLattice :=
  (mem_squareLattice_iff _).2 ⟨m, n, rfl⟩

/-- A lattice vector `m + i n` determines `m` and `n`. -/
theorem lattice_vector_inj {m n m' n' : ℤ}
    (h : (m : ℂ) + Complex.I * (n : ℂ) = (m' : ℂ) + Complex.I * (n' : ℂ)) : m = m' ∧ n = n' := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp at h₁ h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Every complex number is a lattice translate of a point of norm at most `2`. -/
theorem exists_square_reduction (z : ℂ) :
    ∃ m n : ℤ, ‖z - ((m : ℂ) + Complex.I * (n : ℂ))‖ ≤ 2 := by
  refine ⟨⌊z.re⌋, ⌊z.im⌋, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ : (z - ((⌊z.re⌋ : ℂ) + Complex.I * (⌊z.im⌋ : ℂ))).re = Int.fract z.re := by
    simp
  have h₂ : (z - ((⌊z.re⌋ : ℂ) + Complex.I * (⌊z.im⌋ : ℂ))).im = Int.fract z.im := by
    simp
  rw [h₁, h₂, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
  linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]

/-- A continuous map from `ℂ` with values in the square lattice is constant. -/
theorem lattice_valued_const {h : ℂ → ℂ} (hc : Continuous h) (hm : ∀ z, h z ∈ squareLattice)
    (z w : ℂ) : h z = h w :=
  congrArg Subtype.val (PreconnectedSpace.constant inferInstance
    (f := fun z => (⟨h z, hm z⟩ : squareLattice)) (hc.subtype_mk _))

/-- The complex structure of the square torus. -/
def squareTorusAtlas : Atlas ℂ (ℂ ⧸ squareLattice) where
  charts := DiscreteQuotient.chartedSpace squareLattice
  manifold := DiscreteQuotient.isManifold squareLattice 1

/-- The product complex structure on `ℂ × (ℂ ⧸ Λ)`. -/
def squareTotalAtlas : Atlas (ℂ × ℂ) (ℂ × (ℂ ⧸ squareLattice)) where
  charts := (prodChartedSpace ℂ ℂ ℂ (ℂ ⧸ squareLattice) :
    ChartedSpace (ℂ × ℂ) (ℂ × (ℂ ⧸ squareLattice)))
  manifold := by
    have h : IsManifold (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 1 (ℂ × (ℂ ⧸ squareLattice)) := inferInstance
    rw [← modelWithCornersSelf_prod] at h
    exact h

/-- The lattice vector `m + i n` of `g = (m, n)`. -/
def squareShift (g : Multiplicative (ℤ × ℤ)) : ℂ :=
  ((Multiplicative.toAdd g).1 : ℂ) + Complex.I * ((Multiplicative.toAdd g).2 : ℂ)

/-- The action of `ℤ²` on `ℂ × (ℂ ⧸ Λ)` by `(m, n) • (z, [w]) = (z + m + i n, [w + n / 2])`. -/
def squareAffineAction : MulAction (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice)) where
  smul g y := (y.1 + squareShift g,
    y.2 + squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2))
  one_smul y := by
    show (y.1 + squareShift (1 : Multiplicative (ℤ × ℤ)), y.2 + squareLattice.mkQ
      (((Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ))).2 : ℂ) / 2)) = y
    simp [squareShift]
  mul_smul g h y := by
    show (y.1 + squareShift (g * h),
        y.2 + squareLattice.mkQ (((Multiplicative.toAdd (g * h)).2 : ℂ) / 2)) =
      (y.1 + squareShift h + squareShift g,
        y.2 + squareLattice.mkQ (((Multiplicative.toAdd h).2 : ℂ) / 2) +
          squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2))
    simp only [squareShift, toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp only [add_div, map_add]; abel

/-- The action formula. -/
theorem squareAffineAction_apply (g : Multiplicative (ℤ × ℤ)) (z w : ℂ) :
    letI := squareAffineAction
    g • (z,squareLattice.mkQ w) =
      (z+(g.toAdd.1 : ℂ)+Complex.I*(g.toAdd.2 : ℂ),
       squareLattice.mkQ (w+(g.toAdd.2 : ℂ)/2)) := by
  show (z + squareShift g, squareLattice.mkQ w +
    squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2)) = _
  rw [← map_add, squareShift, add_assoc]

attribute [local instance] squareAffineAction

/-- The action on points of `ℂ × (ℂ ⧸ Λ)`. -/
theorem square_smul_def (g : Multiplicative (ℤ × ℤ)) (y : ℂ × (ℂ ⧸ squareLattice)) :
    g • y = (y.1 + squareShift g,
      y.2 + squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2)) := rfl

/-- The quotient of `ℂ × (ℂ ⧸ Λ)` by the action of `ℤ²`. -/
def SquareAffineQuotient : Type :=
  letI := squareAffineAction
  MulAction.orbitRel.Quotient (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice))

instance squareAffineQuotientTopology : TopologicalSpace SquareAffineQuotient := by
  unfold SquareAffineQuotient
  infer_instance

/-- The action of `ℤ²` is a quotient covering. -/
theorem square_isQuotientCoveringMap :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative (ℤ × ℤ))
      (ℂ × (ℂ ⧸ squareLattice)))) (Multiplicative (ℤ × ℤ)) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    show Continuous fun y : ℂ × (ℂ ⧸ squareLattice) => (y.1 + squareShift g,
      y.2 + squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2))
    fun_prop
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [Quotient.eq, MulAction.orbitRel_apply]
  disjoint e := by
    refine ⟨Metric.ball e.1 (1 / 4) ×ˢ univ,
      prod_mem_nhds (Metric.ball_mem_nhds _ (by norm_num)) Filter.univ_mem, fun g hg => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hv⟩ := hg
    have h₁ : dist (u.1 + squareShift g) e.1 < 1 / 4 := hv.1
    have h₂ : dist u.1 e.1 < 1 / 4 := hu.1
    have hs : ‖squareShift g‖ < 1 / 2 := by
      have := dist_triangle (u.1 + squareShift g) e.1 u.1
      rw [dist_comm e.1, dist_eq_norm, add_sub_cancel_left] at this
      linarith
    have hre : |((Multiplicative.toAdd g).1 : ℝ)| < 1 := by
      have := Complex.abs_re_le_norm (squareShift g)
      have e : (squareShift g).re = ((Multiplicative.toAdd g).1 : ℝ) := by simp [squareShift]
      rw [e] at this
      linarith
    have him : |((Multiplicative.toAdd g).2 : ℝ)| < 1 := by
      have := Complex.abs_im_le_norm (squareShift g)
      have e : (squareShift g).im = ((Multiplicative.toAdd g).2 : ℝ) := by simp [squareShift]
      rw [e] at this
      linarith
    have h1 : (Multiplicative.toAdd g).1 = 0 := by
      have : |(Multiplicative.toAdd g).1| < 1 := by exact_mod_cast hre
      rw [abs_lt] at this; omega
    have h2 : (Multiplicative.toAdd g).2 = 0 := by
      have : |(Multiplicative.toAdd g).2| < 1 := by exact_mod_cast him
      rw [abs_lt] at this; omega
    show Multiplicative.toAdd g = 0
    exact Prod.ext h1 h2

/-- The action of `ℤ²` is by holomorphic maps. -/
theorem square_smul_hol (g : Multiplicative (ℤ × ℤ)) :
    Hol squareTotalAtlas.charts squareTotalAtlas.charts
      (fun y : ℂ × (ℂ ⧸ squareLattice) => g • y) := by
  let _t := squareTotalAtlas.charts
  show ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) 1 (fun y : ℂ × (ℂ ⧸ squareLattice) =>
    (y.1 + squareShift g, y.2 + squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2)))
  rw [modelWithCornersSelf_prod]
  exact ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
    ((contMDiff_add (𝓘(ℂ, ℂ)) 1).comp (contMDiff_snd.prodMk contMDiff_const))

/-- The complex structure of the quotient surface. -/
def squareExampleAtlas : Atlas (ℂ × ℂ) SquareAffineQuotient :=
  quotientAtlas squareTotalAtlas square_isQuotientCoveringMap square_smul_hol

/-- The lattice vectors project to zero in the torus. -/
theorem squareShift_mem (g : Multiplicative (ℤ × ℤ)) : squareShift g ∈ squareLattice :=
  lattice_vector_mem _ _

/-- The projection `[z, w] ↦ [z]` to the square torus. -/
def squareExampleProjection : SquareAffineQuotient → (ℂ ⧸ squareLattice) :=
  Quotient.lift (fun y : ℂ × (ℂ ⧸ squareLattice) => squareLattice.mkQ y.1) (by
    intro y y' h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    show squareLattice.mkQ (y'.1 + squareShift g) = squareLattice.mkQ y'.1
    rw [map_add, add_eq_left]
    exact (Submodule.Quotient.mk_eq_zero squareLattice).2 (squareShift_mem g))

/-- The projection on representatives. -/
theorem squareExampleProjection_mk (z : ℂ) (w : ℂ ⧸ squareLattice) :
    squareExampleProjection (show SquareAffineQuotient from
      (letI := squareAffineAction; Quotient.mk _ (z,w))) = squareLattice.mkQ z := rfl


/-- A doubly lattice-periodic entire function up to the shift `1/2` does not exist: `f'` would be
doubly periodic, hence constant, and the real parts of the two lattice conditions disagree. -/
theorem no_entire_affine_lift_aux :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z, f (z+1)-f z ∈ squareLattice) ∧
      (∀ z, f (z+Complex.I)-f z-(1/2 : ℂ) ∈ squareLattice) := by
  rintro ⟨f, hf, h1, hI⟩
  have hc1 := lattice_valued_const (h := fun z => f (z + 1) - f z)
    ((hf.continuous.comp (continuous_add_const 1)).sub hf.continuous) h1
  have hcI := lattice_valued_const (h := fun z => f (z + Complex.I) - f z - (1 / 2 : ℂ))
    (((hf.continuous.comp (continuous_add_const Complex.I)).sub hf.continuous).sub
      continuous_const) hI
  have hper : ∀ v : ℂ, (∀ z, f (z + v) - f z = f (0 + v) - f 0) →
      Function.Periodic (deriv f) v := by
    intro v hv z
    have hfun : (fun w => f (w + v)) = fun w => f w + (f (0 + v) - f 0) :=
      funext fun w => by linear_combination hv w
    have := congrArg (fun φ => deriv φ z) hfun
    simp only [deriv_comp_add_const, deriv_add_const] at this
    exact this
  have hp1 : Function.Periodic (deriv f) 1 := hper 1 fun z => hc1 z 0
  have hpI : Function.Periodic (deriv f) Complex.I :=
    hper Complex.I fun z => by linear_combination hcI z 0
  have hd : Differentiable ℂ (deriv f) := hf.deriv
  have hb : Bornology.IsBounded (range (deriv f)) := by
    refine ((isCompact_closedBall (0 : ℂ) 2).image hd.continuous).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨m, n, hmn⟩ := exists_square_reduction z
    refine ⟨z - ((m : ℂ) + Complex.I * (n : ℂ)), by simpa [dist_eq_norm] using hmn, ?_⟩
    have hv : Function.Periodic (deriv f) ((m : ℂ) + Complex.I * (n : ℂ)) := by
      have := (hp1.int_mul m).add_period (hpI.int_mul n)
      rwa [mul_one, mul_comm (n : ℂ)] at this
    exact hv.sub_eq z
  obtain ⟨α, hα⟩ := hd.exists_const_forall_eq_of_bounded hb
  have hlin : ∀ z, f z = α * z + f 0 := by
    intro z
    have hk : Differentiable ℂ (fun w => f w - α * w) := hf.sub (differentiable_id.const_mul α)
    have hk' : ∀ w, deriv (fun w => f w - α * w) w = 0 := by
      intro w
      have hd' : HasDerivAt (fun w => f w - α * w) (deriv f w - α * 1) w :=
        (hf w).hasDerivAt.sub ((hasDerivAt_id w).const_mul α)
      rw [hd'.deriv, hα w]
      ring
    have := is_const_of_deriv_eq_zero hk hk' z 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  have e1 : f (0 + 1) - f 0 = α := by rw [hlin (0 + 1)]; ring
  have eI : f (0 + Complex.I) - f 0 - 1 / 2 = α * Complex.I - 1 / 2 := by
    rw [hlin (0 + Complex.I)]; ring
  have hα1 := h1 0
  have hαI := hI 0
  rw [e1] at hα1
  rw [eI] at hαI
  obtain ⟨a, b, hab⟩ := (mem_squareLattice_iff _).1 hα1
  obtain ⟨c, d, hcd⟩ := (mem_squareLattice_iff _).1 hαI
  rw [← hab] at hcd
  have hre := congrArg Complex.re hcd
  simp at hre
  have h2 : ((2 * (c + b) : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * (c + b) : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- Local inverses of the torus projection belong to the maximal atlas of the torus. -/
theorem mkQ_localInverse_mem_maximalAtlas (y : ℂ) :
    (DiscreteQuotient.quotient_localHomeomorph squareLattice).localInverseAt y ∈
      IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 (ℂ ⧸ squareLattice) := by
  have key : ∀ e e' : OpenPartialHomeomorph (ℂ ⧸ squareLattice) ℂ,
      (e.symm : ℂ → ℂ ⧸ squareLattice) = squareLattice.mkQ →
      (e'.symm : ℂ → ℂ ⧸ squareLattice) = squareLattice.mkQ →
      e.symm.trans e' ∈ contDiffGroupoid 1 𝓘(ℂ, ℂ) := by
    have one : ∀ e e' : OpenPartialHomeomorph (ℂ ⧸ squareLattice) ℂ,
        (e.symm : ℂ → ℂ ⧸ squareLattice) = squareLattice.mkQ →
        (e'.symm : ℂ → ℂ ⧸ squareLattice) = squareLattice.mkQ →
        ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source := by
      intro e e' he he'
      refine contDiffOn_of_sub_mem_discrete squareLattice (e.symm.trans e').continuousOn ?_ 1
      intro z hz
      apply (Submodule.Quotient.eq squareLattice).mp
      have h1 : e.symm z ∈ e'.source := hz.2
      show squareLattice.mkQ (e' (e.symm z)) = squareLattice.mkQ z
      rw [← he', e'.left_inv h1, he, he']
    intro e e' he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using one e e' he he'
    · have := one e' e he' he
      simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using this
  have hψ := (DiscreteQuotient.quotient_localHomeomorph squareLattice).localInverseAt_symm y
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e' he'
  obtain ⟨x, rfl⟩ := he'
  exact ⟨key _ _ hψ (DiscreteQuotient.chart_symm squareLattice x),
    key _ _ (DiscreteQuotient.chart_symm squareLattice x) hψ⟩

/-- The projection is continuous. -/
theorem squareExampleProjection_continuous : Continuous squareExampleProjection :=
  Continuous.quotient_lift (squareLattice.continuous_mkQ.comp continuous_fst) _

/-- The quotient surface is compact. -/
theorem squareAffineQuotient_compact : CompactSpace SquareAffineQuotient := by
  have _ : CompactSpace (ℂ ⧸ squareLattice) := by
    let _ := squareLattice_full
    exact lattice_compactSpace squareLattice
  refine ⟨?_⟩
  have hK : IsCompact ((Metric.closedBall (0 : ℂ) 2) ×ˢ (univ : Set (ℂ ⧸ squareLattice))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  have himage : (Quotient.mk (MulAction.orbitRel (Multiplicative (ℤ × ℤ))
      (ℂ × (ℂ ⧸ squareLattice)))) '' ((Metric.closedBall (0 : ℂ) 2) ×ˢ univ) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := square_isQuotientCoveringMap.surjective x
    obtain ⟨m, n, hmn⟩ := exists_square_reduction y.1
    let g : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (-m, -n)
    refine ⟨g • y, ⟨?_, trivial⟩, Quotient.sound (MulAction.orbitRel_apply.2
      (MulAction.mem_orbit y g))⟩
    show y.1 + squareShift g ∈ Metric.closedBall 0 2
    rw [Metric.mem_closedBall, dist_zero_right]
    have : y.1 + squareShift g = y.1 - ((m : ℂ) + Complex.I * (n : ℂ)) := by
      simp only [squareShift, g, toAdd_ofAdd, Int.cast_neg]; ring
    rw [this]
    exact hmn
  have := hK.image square_isQuotientCoveringMap.toIsQuotientMap.continuous
  rw [himage] at this
  exact this

/-- The projection is a holomorphic submersion. -/
theorem squareExampleProjection_submersive :
    Submersive squareExampleAtlas.charts squareTorusAtlas.charts squareExampleProjection := by
  let _c := squareExampleAtlas.charts
  have _j := squareExampleAtlas.manifold
  let _t := squareTotalAtlas.charts
  have hq := square_isQuotientCoveringMap
  have hL := DiscreteQuotient.quotient_localHomeomorph squareLattice
  refine ⟨ℂ, inferInstance, inferInstance, fun x => ?_⟩
  let e := chartAt (ℂ × ℂ) x
  have he_symm : ∀ z : ℂ × ℂ, e.symm z =
      Quotient.mk (MulAction.orbitRel (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice)))
        (z.1, squareLattice.mkQ z.2) := by
    intro z
    have hsymm := congrFun (CoveringQuotient.chart_symm (E := ℂ × ℂ) hq
      (show Quotient (MulAction.orbitRel (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice)))
        from x)) z
    refine hsymm.trans (congrArg (Quotient.mk _) (Prod.ext rfl ?_))
    show (DiscreteQuotient.chart squareLattice (CoveringQuotient.representative hq x).2).symm z.2 = _
    rw [DiscreteQuotient.chart_symm]
  let p := (e x).1
  let ψ := hL.localInverseAt p
  have hψsymm : (ψ.symm : ℂ → ℂ ⧸ squareLattice) = squareLattice.mkQ := hL.localInverseAt_symm p
  have hπ : ∀ z : ℂ × ℂ, squareExampleProjection (e.symm z) = squareLattice.mkQ z.1 := by
    intro z
    rw [he_symm]
    rfl
  have hπx : squareExampleProjection x = squareLattice.mkQ p := by
    rw [← hπ (e x), e.left_inv (mem_chart_source _ x)]
  let S := e.source ∩ e ⁻¹' (ψ.target ×ˢ (univ : Set ℂ))
  have hS : IsOpen S := e.isOpen_inter_preimage (ψ.open_target.prod isOpen_univ)
  have hxS : x ∈ S := ⟨mem_chart_source _ x, hL.self_mem_localInverseAt_target, trivial⟩
  have hsrc : (e.restr S).source = S := by
    rw [OpenPartialHomeomorph.restr_source, hS.interior_eq]
    exact inter_eq_right.2 inter_subset_left
  refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt
    squareExampleProjection_continuous.continuousAt (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ))
    (e.restr S) ψ (by rw [hsrc]; exact hxS) ?_
    (restr_mem_maximalAtlas _ (StructureGroupoid.chart_mem_maximalAtlas _ x) hS)
    (mkQ_localInverse_mem_maximalAtlas p) ?_
  · rw [hπx]
    exact hL.apply_self_mem_localInverseAt_source
  · intro z hz
    simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hz
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Function.comp_apply]
    rw [OpenPartialHomeomorph.restr_target, hS.interior_eq] at hz
    have hz2 : e (e.symm z) ∈ ψ.target ×ˢ (univ : Set ℂ) := hz.2.2
    rw [e.right_inv hz.1] at hz2
    show ψ (squareExampleProjection (e.symm z)) = z.1
    rw [hπ, ← hψsymm]
    exact ψ.right_inv hz2.1

/-- The local inverses of the torus projection give holomorphic lifts. -/
theorem torus_lift_differentiable {τ : ℂ → ℂ ⧸ squareLattice}
    (hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 τ) {f : ℂ → ℂ} (hf : Continuous f)
    (hfτ : ∀ z, squareLattice.mkQ (f z) = τ z) : Differentiable ℂ f := by
  intro z
  have hL := DiscreteQuotient.quotient_localHomeomorph squareLattice
  let ψ := hL.localInverseAt (f z)
  have hmem : τ z ∈ ψ.source := by rw [← hfτ z]; exact hL.apply_self_mem_localInverseAt_source
  have hψ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 ψ (τ z) :=
    (contMDiffOn_of_mem_maximalAtlas (mkQ_localInverse_mem_maximalAtlas (f z))).contMDiffAt
      (ψ.open_source.mem_nhds hmem)
  have heq : f =ᶠ[𝓝 z] ψ ∘ τ := by
    refine ComplexManifold.lifts_eventuallyEq hL hf.continuousAt
      ((ψ.continuousAt hmem).comp hτ.continuous.continuousAt) ?_ ?_
    · show f z = ψ (τ z)
      rw [← hfτ z]
      exact hL.localInverseAt_apply_self.symm
    · filter_upwards [hτ.continuous.continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds hmem)] with w hw
      show squareLattice.mkQ (f w) = squareLattice.mkQ (ψ (τ w))
      rw [hfτ w]
      exact (hL.apply_localInverseAt_of_mem hw).symm
  have h := (hψ.comp z hτ.contMDiffAt).congr_of_eventuallyEq heq
  exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by norm_num)

/-- The projection has no holomorphic section. -/
theorem square_no_section :
    ¬ ∃ s : (ℂ ⧸ squareLattice) → SquareAffineQuotient,
      Hol squareTorusAtlas.charts squareExampleAtlas.charts s ∧
      squareExampleProjection ∘ s = id := by
  rintro ⟨s, hs, hps⟩
  let _c := squareExampleAtlas.charts
  have _j := squareExampleAtlas.manifold
  let _t := squareTotalAtlas.charts
  let _c' : ChartedSpace (ℂ × ℂ)
      (Quotient (MulAction.orbitRel (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice)))) :=
    squareExampleAtlas.charts
  have hq := square_isQuotientCoveringMap
  let q : ℂ × (ℂ ⧸ squareLattice) → SquareAffineQuotient :=
    Quotient.mk (MulAction.orbitRel (Multiplicative (ℤ × ℤ)) (ℂ × (ℂ ⧸ squareLattice)))
  let h : ℂ → SquareAffineQuotient := s ∘ squareLattice.mkQ
  have hs' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 1 s := hs
  have hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 1 h :=
    hs'.comp (DiscreteQuotient.contMDiff_mkQ squareLattice 1)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨h, hh.continuous⟩ 0 (CoveringQuotient.representative hq (h 0))
    (CoveringQuotient.project_representative hq _)
  have hFq : ∀ z, q (F z) = h z := fun z => congrFun hF z
  have hc : ∀ z, (F z).1 - z ∈ squareLattice := by
    intro z
    apply (Submodule.Quotient.eq squareLattice).1
    have := congrFun hps (squareLattice.mkQ z)
    show squareExampleProjection (q (F z)) = squareLattice.mkQ z
    rw [hFq z]
    exact this
  have hconst := lattice_valued_const (h := fun z => (F z).1 - z)
    ((continuous_fst.comp F.continuous).sub continuous_id) hc
  -- `F` is holomorphic
  have hFhol : ∀ z, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) 1 F z := by
    intro z
    let L := CoveringQuotient.localInverse hq (F z)
    have hLhol := (quotient_locally_biholomorphic squareTotalAtlas hq square_smul_hol).2 (F z)
    have hmem : h z ∈ L.source := by
      rw [← hFq z]
      exact hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hLat : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) 1 L (h z) :=
      hLhol.contMDiffAt (L.open_source.mem_nhds hmem)
    have heq : (F : ℂ → ℂ × (ℂ ⧸ squareLattice)) =ᶠ[𝓝 z] L ∘ h := by
      refine ComplexManifold.lifts_eventuallyEq hq.isCoveringMap.isLocalHomeomorph
        F.continuous.continuousAt ((L.continuousAt hmem).comp hh.continuous.continuousAt) ?_ ?_
      · show F z = L (h z)
        rw [← hFq z]
        exact hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self.symm
      · filter_upwards [hh.continuous.continuousAt.preimage_mem_nhds
          (L.open_source.mem_nhds hmem)] with w hw
        show q (F w) = q (L (h w))
        rw [hFq w]
        exact (CoveringQuotient.project_localInverse hq (F z) hw).symm
    exact (hLat.comp z (hh z)).congr_of_eventuallyEq heq
  let τ : ℂ → ℂ ⧸ squareLattice := fun z => (F z).2
  have hτ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 τ := by
    intro z
    have := hFhol z
    rw [modelWithCornersSelf_prod] at this
    exact contMDiffAt_snd.comp z this
  -- the fibre coordinate changes by the action
  have key : ∀ z (m n : ℤ), τ (z + ((m : ℂ) + Complex.I * (n : ℂ))) =
      τ z + squareLattice.mkQ ((n : ℂ) / 2) := by
    intro z m n
    have hv := lattice_vector_mem m n
    have e1 : q (F (z + ((m : ℂ) + Complex.I * (n : ℂ)))) = q (F z) := by
      rw [hFq, hFq]
      show s (squareLattice.mkQ (z + ((m : ℂ) + Complex.I * (n : ℂ)))) = s (squareLattice.mkQ z)
      rw [map_add, show squareLattice.mkQ ((m : ℂ) + Complex.I * (n : ℂ)) = 0 from
        (Submodule.Quotient.mk_eq_zero squareLattice).2 hv, add_zero]
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 e1)
    have h1 : (F z).1 + squareShift g = (F (z + ((m : ℂ) + Complex.I * (n : ℂ)))).1 :=
      congrArg Prod.fst hg
    have hz1 := hconst z 0
    have hz2 := hconst (z + ((m : ℂ) + Complex.I * (n : ℂ))) 0
    have hshift : squareShift g = (m : ℂ) + Complex.I * (n : ℂ) := by
      linear_combination h1 + hz2 - hz1
    obtain ⟨-, hn⟩ := lattice_vector_inj hshift
    have h2 : (F z).2 + squareLattice.mkQ (((Multiplicative.toAdd g).2 : ℂ) / 2) =
        (F (z + ((m : ℂ) + Complex.I * (n : ℂ)))).2 := congrArg Prod.snd hg
    rw [hn] at h2
    exact h2.symm
  -- lift to an entire function
  obtain ⟨f, ⟨-, hf⟩, -⟩ :=
    (mkQ_isAddQuotientCoveringMap squareLattice).isCoveringMap.existsUnique_continuousMap_lifts
      ⟨τ, hτ.continuous⟩ 0 (DiscreteQuotient.representative squareLattice (τ 0))
      (DiscreteQuotient.mkQ_representative squareLattice _)
  have hfτ : ∀ z, squareLattice.mkQ (f z) = τ z := fun z => congrFun hf z
  refine no_entire_affine_lift_aux ⟨f, torus_lift_differentiable hτ f.continuous hfτ,
    fun z => ?_, fun z => ?_⟩
  · apply (Submodule.Quotient.eq squareLattice).1
    show squareLattice.mkQ (f (z + 1)) = squareLattice.mkQ (f z)
    have := key z 1 0
    simp only [Int.cast_one, Int.cast_zero, mul_zero, add_zero, zero_div, map_zero] at this
    rw [hfτ, hfτ, this]
  · rw [sub_sub]
    apply (Submodule.Quotient.eq squareLattice).1
    show squareLattice.mkQ (f (z + Complex.I)) = squareLattice.mkQ (f z + 1 / 2)
    have := key z 0 1
    simp only [Int.cast_one, Int.cast_zero, mul_one, zero_add] at this
    rw [map_add squareLattice.mkQ (f z) (1 / 2), hfτ, hfτ, this]

/-- The quotient surface is a proper holomorphic submersion over the square torus without
holomorphic sections. -/
theorem squareExample_properties :
    IsProperMap squareExampleProjection ∧
    Submersive squareExampleAtlas.charts squareTorusAtlas.charts squareExampleProjection ∧
    ¬ ∃ s : (ℂ ⧸ squareLattice) → SquareAffineQuotient,
      Hol squareTorusAtlas.charts squareExampleAtlas.charts s ∧
      squareExampleProjection ∘ s = id := by
  have _ := squareAffineQuotient_compact
  have _ := (torus_t2_locallyCompact squareLattice).1
  exact ⟨squareExampleProjection_continuous.isProperMap, squareExampleProjection_submersive,
    square_no_section⟩

/-- No entire function `f` satisfies `f (z + 1) - f z ∈ Λ` and `f (z + i) - f z - 1/2 ∈ Λ`. -/
theorem no_entire_affine_lift :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z, f (z+1)-f z ∈ squareLattice) ∧
      (∀ z, f (z+Complex.I)-f z-(1/2 : ℂ) ∈ squareLattice) :=
  no_entire_affine_lift_aux

end

end ComplexGeometry

end
