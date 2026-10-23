/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics

/-! # Complex manifolds of countable smooth fans -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uI
structure SmoothCone (n : ℕ) where
  basis : Module.Basis (Fin n) ℤ (Fin n → ℤ)
  dimension : ℕ
  dimension_le : dimension ≤ n
namespace SmoothCone
variable {n : ℕ}
def realCone (σ : SmoothCone n) : Set (Fin n → ℝ) :=
  {v | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, σ.dimension ≤ i.val → t i=0) ∧
    v=∑ i, t i • (fun j => (σ.basis i j : ℝ))}
def characterMonoid (σ : SmoothCone n) : AddSubmonoid (Fin n → ℤ) where
  carrier := {m | ∀ i, i.val < σ.dimension → 0 ≤ dotProduct m (σ.basis i)}
  zero_mem' := by intro i hi; simp
  add_mem' := by
    intro x y hx hy i hi
    rw [add_dotProduct]
    exact add_nonneg (hx i hi) (hy i hi)
abbrev characterPoint (σ : SmoothCone n) := Multiplicative σ.characterMonoid →* ℂ
instance characterPointTopology (σ : SmoothCone n) : TopologicalSpace σ.characterPoint :=
  TopologicalSpace.induced (fun p : σ.characterPoint => (fun m : Multiplicative σ.characterMonoid => p m)) inferInstance

def smoothChartOpen (σ : SmoothCone n) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{z | ∀ i, σ.dimension ≤ i.val → z i ≠ 0},by
    have h (i : Fin n) : IsOpen {z : Fin n → ℂ | σ.dimension ≤ i.val → z i ≠ 0} := by
      by_cases hi : σ.dimension ≤ i.val
      · convert (isOpen_ne (x := (0:ℂ))).preimage
          (continuous_apply i : Continuous (fun z : Fin n → ℂ => z i)) using 1
        ext z
        simp [hi]
      · simpa [hi] using (isOpen_univ : IsOpen (Set.univ : Set (Fin n → ℂ)))
    simpa only [Set.iInter_ofPred] using isOpen_iInter_of_finite h⟩

/-- The dual integral basis evaluates to the Kronecker delta. -/
theorem dual_basis_pair (σ : SmoothCone n) (i k : Fin n) :
    dotProduct (fun j => σ.basis.repr (Pi.single j 1) i) (σ.basis k) = if k=i then 1 else 0 := by
  have h : ∑ j, (σ.basis k j) • (Pi.single j (1:ℤ)) = σ.basis k := by
    ext l
    simp [Pi.single_apply]
  have h' := congrArg (fun v => σ.basis.repr v i) h
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, dotProduct, mul_comm] using h'

def characterCoordinate (σ : SmoothCone n) (i : Fin n) : σ.characterMonoid :=
  ⟨(fun j => σ.basis.repr (Pi.single j 1) i),by
    intro k hk
    rw [dual_basis_pair]
    split <;> norm_num⟩

/-- Every integral character is the linear combination of the dual basis with its evaluations. -/
theorem character_decomposition (σ : SmoothCone n) (m : Fin n → ℤ) :
    (∑ i, dotProduct m (σ.basis i) • (σ.characterCoordinate i).val) = m := by
  ext j
  have h := congrArg (fun v => dotProduct m v) (σ.basis.sum_repr (Pi.single j (1:ℤ)))
  simpa only [dotProduct_sum, dotProduct_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct_single, mul_one, characterCoordinate, mul_comm] using h

/-- Evaluation on the rays identifies the integral dual lattice with integer coordinates. -/
def characterExponents (σ : SmoothCone n) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun m i := dotProduct m (σ.basis i)
  invFun a := ∑ i, a i • (σ.characterCoordinate i).val
  left_inv := character_decomposition σ
  right_inv a := by
    ext k
    simp only [sum_dotProduct, smul_dotProduct, characterCoordinate, dual_basis_pair,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  map_add' m m' := by ext i; exact add_dotProduct _ _ _
  map_smul' a m := by ext i; exact smul_dotProduct _ _ _

/-- Nonnegative exponents on cone rays and arbitrary exponents on the remaining basis vectors. -/
def exponentMonoid (σ : SmoothCone n) : AddSubmonoid (Fin n → ℤ) where
  carrier := {a | ∀ i, i.val < σ.dimension → 0 ≤ a i}
  zero_mem' := by simp
  add_mem' := fun ha hb i hi => add_nonneg (ha i hi) (hb i hi)

/-- Integral characters as their exponent vectors in the smooth chart. -/
def characterExponentEquiv (σ : SmoothCone n) : σ.characterMonoid ≃+ σ.exponentMonoid where
  toFun m := ⟨σ.characterExponents m.val,m.property⟩
  invFun a := ⟨σ.characterExponents.symm a.val,by
    intro i hi
    have h := congrFun (σ.characterExponents.apply_symm_apply a.val) i
    change 0 ≤ σ.characterExponents (σ.characterExponents.symm a.val) i
    rw [h]
    exact a.property i hi⟩
  left_inv m := Subtype.ext (σ.characterExponents.symm_apply_apply m.val)
  right_inv a := Subtype.ext (σ.characterExponents.apply_symm_apply a.val)
  map_add' m m' := Subtype.ext (map_add σ.characterExponents m.val m'.val)

/-- The negative coordinate character exists in the invertible directions. -/
def negativeCharacterCoordinate (σ : SmoothCone n) (i : Fin n) (hi : σ.dimension ≤ i.val) :
    σ.characterMonoid :=
  ⟨-(σ.characterCoordinate i).val,by
    intro j hj
    change 0 ≤ dotProduct (-(fun k => σ.basis.repr (Pi.single k 1) i)) (σ.basis j)
    rw [neg_dotProduct, dual_basis_pair]
    have hji : j ≠ i := by intro h; subst j; omega
    simp [hji]⟩

/-- Evaluation of an invertible coordinate is nonzero and its inverse is the negative character. -/
theorem characterCoordinate_unit (σ : SmoothCone n) (p : σ.characterPoint)
    (i : Fin n) (hi : σ.dimension ≤ i.val) :
    p (Multiplicative.ofAdd (σ.characterCoordinate i)) ≠ 0 ∧
      p (Multiplicative.ofAdd (σ.negativeCharacterCoordinate i hi)) =
        (p (Multiplicative.ofAdd (σ.characterCoordinate i)))⁻¹ := by
  have he : σ.characterCoordinate i + σ.negativeCharacterCoordinate i hi = 0 := by
    apply Subtype.ext
    exact add_neg_cancel _
  have hp : p (Multiplicative.ofAdd (σ.characterCoordinate i)) *
      p (Multiplicative.ofAdd (σ.negativeCharacterCoordinate i hi)) = 1 := by
    rw [← map_mul]
    change p (Multiplicative.ofAdd (σ.characterCoordinate i + σ.negativeCharacterCoordinate i hi))=1
    rw [he]
    exact map_one p
  have hn : p (Multiplicative.ofAdd (σ.characterCoordinate i)) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hp
    exact zero_ne_one hp
  refine ⟨hn,?_⟩
  apply mul_left_cancel₀ hn
  rw [hp,mul_inv_cancel₀ hn]

/-- A permitted integral multiple of a coordinate character. -/
def signedCharacter (σ : SmoothCone n) (i : Fin n) (a : ℤ)
    (ha : i.val < σ.dimension → 0 ≤ a) : σ.characterMonoid :=
  ⟨a • (σ.characterCoordinate i).val,by
    intro j hj
    change 0 ≤ dotProduct (a • (fun k => σ.basis.repr (Pi.single k 1) i)) (σ.basis j)
    rw [smul_dotProduct, dual_basis_pair]
    by_cases hji : j=i
    · subst j
      simpa using ha hj
    · simp [hji]⟩

/-- Evaluation of a multiple of a coordinate character is the corresponding integer power. -/
theorem signedCharacter_eval (σ : SmoothCone n) (p : σ.characterPoint)
    (i : Fin n) (a : ℤ) (ha : i.val < σ.dimension → 0 ≤ a) :
    p (Multiplicative.ofAdd (σ.signedCharacter i a ha)) =
      p (Multiplicative.ofAdd (σ.characterCoordinate i)) ^ a := by
  cases a with
  | ofNat k =>
    have he : σ.signedCharacter i (k:ℤ) ha = k • σ.characterCoordinate i := by
      apply Subtype.ext
      simp [signedCharacter]
    change p (Multiplicative.ofAdd (σ.signedCharacter i (k:ℤ) ha)) =
      p (Multiplicative.ofAdd (σ.characterCoordinate i)) ^ (k:ℤ)
    rw [he, ofAdd_nsmul, map_pow, zpow_natCast]
  | negSucc k =>
    have hi : σ.dimension ≤ i.val := by
      by_contra h
      have := ha (by omega)
      omega
    have he : σ.signedCharacter i (Int.negSucc k) ha = (k+1) • σ.negativeCharacterCoordinate i hi := by
      apply Subtype.ext
      ext j
      simp [signedCharacter,negativeCharacterCoordinate,Int.negSucc_eq]
      ring
    rw [he,ofAdd_nsmul,map_pow,(σ.characterCoordinate_unit p i hi).2]
    simp [zpow_negSucc]

/-- The monomial character associated to a point in a smooth affine chart. -/
def characterOfCoordinates (σ : SmoothCone n) (z : σ.smoothChartOpen) : σ.characterPoint where
  toFun m := ∏ i, z.val i ^ dotProduct m.toAdd.val (σ.basis i)
  map_one' := by simp
  map_mul' m m' := by
    change (∏ i, z.val i ^ dotProduct (m.toAdd.val+m'.toAdd.val) (σ.basis i)) = _
    simp only [add_dotProduct]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    apply zpow_add'
    by_cases hd : σ.dimension ≤ i.val
    · exact Or.inl (z.property i hd)
    · have h1 := m.toAdd.property i (by omega)
      have h2 := m'.toAdd.property i (by omega)
      right
      by_cases hs : dotProduct m.toAdd.val (σ.basis i)+dotProduct m'.toAdd.val (σ.basis i)=0
      · right
        constructor <;> omega
      · exact Or.inl hs

/-- Evaluation on the coordinate characters gives a point of the affine chart. -/
def coordinatesOfCharacter (σ : SmoothCone n) (p : σ.characterPoint) : σ.smoothChartOpen :=
  ⟨(fun i => p (Multiplicative.ofAdd (σ.characterCoordinate i))),
    fun i hi => (σ.characterCoordinate_unit p i hi).1⟩

/-- Monomial evaluation recovers each coordinate. -/
theorem coordinates_character (σ : SmoothCone n) (z : σ.smoothChartOpen) :
    σ.coordinatesOfCharacter (σ.characterOfCoordinates z)=z := by
  apply Subtype.ext
  ext i
  change (∏ k, z.val k ^ dotProduct (σ.characterCoordinate i).val (σ.basis k)) = z.val i
  simp only [characterCoordinate, dual_basis_pair]
  simp

/-- The monomial with the evaluated coordinates is the original character. -/
theorem character_coordinates (σ : SmoothCone n) (p : σ.characterPoint) :
    σ.characterOfCoordinates (σ.coordinatesOfCharacter p)=p := by
  apply MonoidHom.ext
  intro m
  have he : (∑ i, σ.signedCharacter i (dotProduct m.toAdd.val (σ.basis i)) (m.toAdd.property i)) =
      m.toAdd := by
    apply Subtype.ext
    simpa only [AddSubmonoid.coe_finsetSum, signedCharacter] using σ.character_decomposition m.toAdd.val
  change (∏ i, p (Multiplicative.ofAdd (σ.characterCoordinate i)) ^ dotProduct m.toAdd.val (σ.basis i)) = p m
  calc
    _ = ∏ i, p (Multiplicative.ofAdd (σ.signedCharacter i
        (dotProduct m.toAdd.val (σ.basis i)) (m.toAdd.property i))) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (σ.signedCharacter_eval p i _ _).symm
    _ = p (Multiplicative.ofAdd (∑ i, σ.signedCharacter i
        (dotProduct m.toAdd.val (σ.basis i)) (m.toAdd.property i))) := by rw [ofAdd_sum,map_prod]
    _ = p m := by rw [he]; rfl

/-- Coordinate evaluation is continuous for the character topology. -/
theorem coordinatesOfCharacter_continuous (σ : SmoothCone n) : Continuous σ.coordinatesOfCharacter := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (Multiplicative.ofAdd (σ.characterCoordinate i))).comp continuous_induced_dom

/-- Monomial evaluation is continuous on the smooth affine chart. -/
theorem characterOfCoordinates_continuous (σ : SmoothCone n) : Continuous σ.characterOfCoordinates := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  change Continuous (fun z : σ.smoothChartOpen => ∏ i, z.val i ^ dotProduct m.toAdd.val (σ.basis i))
  apply continuous_finsetProd
  intro i hi
  apply continuous_iff_continuousAt.mpr
  intro z
  have hA : AnalyticAt ℂ (fun w : Fin n → ℂ => w i ^ dotProduct m.toAdd.val (σ.basis i)) z.val := by
    by_cases hd : σ.dimension ≤ i.val
    · exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z.val).zpow (z.property i hd)
    · exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z.val).zpow_nonneg (m.toAdd.property i (by omega))
  exact hA.continuousAt.comp continuous_subtype_val.continuousAt

def coordinateHomeomorph (σ : SmoothCone n) : σ.characterPoint ≃ₜ σ.smoothChartOpen where
  toFun := σ.coordinatesOfCharacter
  invFun := σ.characterOfCoordinates
  left_inv := σ.character_coordinates
  right_inv := σ.coordinates_character
  continuous_toFun := σ.coordinatesOfCharacter_continuous
  continuous_invFun := σ.characterOfCoordinates_continuous

theorem coordinateHomeomorph_apply (σ : SmoothCone n) (p : σ.characterPoint) (i : Fin n) :
    (σ.coordinateHomeomorph p).val i=p (Multiplicative.ofAdd (σ.characterCoordinate i)) := rfl

theorem coordinateHomeomorph_inverse (σ : SmoothCone n) (z : σ.smoothChartOpen) (m : σ.characterMonoid) :
    σ.coordinateHomeomorph.symm z (Multiplicative.ofAdd m) =
      ∏ i, z.val i ^ dotProduct m.val (σ.basis i) := rfl

def atlas (σ : SmoothCone n) : Atlas (Fin n → ℂ) σ.characterPoint where
  charts := ManifoldAtlasTransport.chartedSpace (H := Fin n → ℂ) σ.coordinateHomeomorph.symm
  manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, Fin n → ℂ) 1 σ.coordinateHomeomorph.symm

theorem coordinateHomeomorph_biholomorphic (σ : SmoothCone n) :
    Bihol σ.atlas.charts (inferInstance : ChartedSpace (Fin n → ℂ) σ.smoothChartOpen)
      σ.coordinateHomeomorph := by
  obtain ⟨d,hd⟩ := ComplexManifold.transport_biholomorph (E := Fin n → ℂ) σ.coordinateHomeomorph.symm
  letI := σ.atlas.charts
  have hfun : ∀ x, d x=σ.coordinateHomeomorph.symm x := by
    intro x
    change d.toHomeomorph x=σ.coordinateHomeomorph.symm x
    rw [hd]
  have hsymm : ∀ x, d.symm x=σ.coordinateHomeomorph x := by
    intro x
    rw [← Diffeomorph.coe_toHomeomorph_symm,hd]
    rfl
  exact ⟨d.symm.contMDiff.congr (fun x => (hsymm x).symm),
    d.contMDiff.congr (fun x => (hfun x).symm)⟩

def IsFace (σ τ : SmoothCone n) : Prop :=
  ∃ l : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ τ.realCone, 0 ≤ l v) ∧
    σ.realCone={v ∈ τ.realCone | l v=0}

/-- Each ray generating a smooth cone belongs to it. -/
theorem ray_mem (σ : SmoothCone n) (i : Fin n) (hi : i.val < σ.dimension) :
    (fun j => (σ.basis i j:ℝ)) ∈ σ.realCone := by
  refine ⟨Pi.single i 1,?_,?_,?_⟩
  · intro j
    simp only [Pi.single_apply]
    split <;> norm_num
  · intro j hj
    have hji : j ≠ i := by intro h; subst j; omega
    simp [Pi.single_apply,hji]
  · ext j
    simp [Pi.single_apply,ite_apply]

/-- Integral character inequalities hold on every real point of the cone. -/
theorem character_nonneg (σ : SmoothCone n) (m : σ.characterMonoid)
    (v : Fin n → ℝ) (hv : v ∈ σ.realCone) :
    0 ≤ dotProduct (fun j => (m.val j:ℝ)) v := by
  obtain ⟨t,ht,hs,rfl⟩ := hv
  rw [dotProduct_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [dotProduct_smul, smul_eq_mul]
  by_cases hd : i.val < σ.dimension
  · apply mul_nonneg (ht i)
    have h : 0 ≤ dotProduct m.val (σ.basis i) := m.property i hd
    have h' : (0:ℝ) ≤ ((dotProduct m.val (σ.basis i):ℤ):ℝ) := by exact_mod_cast h
    simpa only [dotProduct, Int.cast_sum, Int.cast_mul] using h'
  · rw [hs i (by omega),zero_mul]

/-- Face inclusion reverses the inclusion of character monoids. -/
theorem characterMonoid_antitone (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    τ.characterMonoid ≤ σ.characterMonoid := by
  obtain ⟨l,hl,he⟩ := h
  intro m hm i hi
  have hv := σ.ray_mem i hi
  rw [he] at hv
  have hp := τ.character_nonneg ⟨m,hm⟩ _ hv.1
  have h' : (0:ℝ) ≤ ((dotProduct m (σ.basis i):ℤ):ℝ) := by
    simpa only [dotProduct, Int.cast_sum, Int.cast_mul] using hp
  exact_mod_cast h'

def faceEmbedding (σ τ : SmoothCone n) (h : σ.IsFace τ) : σ.characterPoint → τ.characterPoint :=
  fun p =>
  { toFun := fun m => p (Multiplicative.ofAdd ⟨m.toAdd.val,σ.characterMonoid_antitone τ h m.toAdd.property⟩)
    map_one' := p.map_one
    map_mul' := by
      intro m m'
      change p (Multiplicative.ofAdd ⟨m.toAdd.val+m'.toAdd.val,_⟩) = _
      exact p.map_mul (Multiplicative.ofAdd ⟨m.toAdd.val,σ.characterMonoid_antitone τ h m.toAdd.property⟩)
        (Multiplicative.ofAdd ⟨m'.toAdd.val,σ.characterMonoid_antitone τ h m'.toAdd.property⟩) }

theorem faceEmbedding_character (σ τ : SmoothCone n) (h : σ.IsFace τ)
    (p : σ.characterPoint) (m : τ.characterMonoid) :
    faceEmbedding σ τ h p (Multiplicative.ofAdd m)=
      p (Multiplicative.ofAdd ⟨m.val,σ.characterMonoid_antitone τ h m.property⟩) := rfl

theorem faceEmbedding_comp (σ τ υ : SmoothCone n)
    (hστ : σ.IsFace τ) (hτυ : τ.IsFace υ) (hσυ : σ.IsFace υ) (p : σ.characterPoint) :
    τ.faceEmbedding υ hτυ (σ.faceEmbedding τ hστ p)=σ.faceEmbedding υ hσυ p := by
  apply MonoidHom.ext
  intro m
  rfl

/-- A character cutting out the complement of an exposed face. -/
def faceCharacter (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) : τ.characterMonoid :=
  ∑ i, if i.val < τ.dimension ∧ l (fun j => (τ.basis i j:ℝ)) ≠ 0 then τ.characterCoordinate i else 0

/-- The face character is one on the omitted rays and zero on the other rays. -/
theorem faceCharacter_pair (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (i : Fin n) :
    dotProduct (τ.faceCharacter l).val (τ.basis i) =
      if i.val < τ.dimension ∧ l (fun j => (τ.basis i j:ℝ)) ≠ 0 then 1 else 0 := by
  classical
  simp only [faceCharacter, AddSubmonoid.coe_finsetSum, sum_dotProduct]
  have he : ∀ k : Fin n,
      dotProduct ((if k.val < τ.dimension ∧ l (fun j => (τ.basis k j:ℝ)) ≠ 0
        then τ.characterCoordinate k else 0 : τ.characterMonoid).val) (τ.basis i) =
      if k=i then (if i.val < τ.dimension ∧ l (fun j => (τ.basis i j:ℝ)) ≠ 0 then 1 else 0) else 0 := by
    intro k
    by_cases hk : k=i
    · subst k
      simp only [if_pos rfl]
      split_ifs <;> simp [characterCoordinate,dual_basis_pair]
    · split_ifs <;> simp_all [characterCoordinate,dual_basis_pair,ne_comm]
  simp_rw [he]
  simp

/-- The face character vanishes on the face. -/
theorem faceCharacter_zero (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) (v : Fin n → ℝ) (hv : v ∈ σ.realCone) :
    dotProduct (fun j => ((τ.faceCharacter l).val j:ℝ)) v=0 := by
  classical
  rw [he] at hv
  obtain ⟨t,ht,hs,hv'⟩ := hv.1
  have hz : ∑ i, t i * l (fun j => (τ.basis i j:ℝ))=0 := by
    simpa only [hv', map_sum, map_smul, smul_eq_mul] using hv.2
  have hn : ∀ i : Fin n, 0 ≤ t i * l (fun j => (τ.basis i j:ℝ)) := by
    intro i
    by_cases hi : i.val < τ.dimension
    · exact mul_nonneg (ht i) (hl _ (τ.ray_mem i hi))
    · rw [hs i (by omega),zero_mul]
  have hzero : ∀ i : Fin n, t i * l (fun j => (τ.basis i j:ℝ))=0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz i (Finset.mem_univ i)
  rw [hv',dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [dotProduct_smul,smul_eq_mul]
  have hp : dotProduct (fun j => ((τ.faceCharacter l).val j:ℝ)) (fun j => (τ.basis i j:ℝ)) =
      if i.val < τ.dimension ∧ l (fun j => (τ.basis i j:ℝ)) ≠ 0 then 1 else 0 := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (τ.faceCharacter_pair l i)
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_one,Int.cast_zero] using hh
  rw [hp]
  split_ifs with h
  · rw [(mul_eq_zero.mp (hzero i)).resolve_right h.2,zero_mul]
  · exact mul_zero _

/-- The negative face character is nonnegative on every ray of the face. -/
theorem negativeFaceCharacter_mem (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    -(τ.faceCharacter l).val ∈ σ.characterMonoid := by
  intro i hi
  have h := σ.faceCharacter_zero τ l hl he _ (σ.ray_mem i hi)
  have hz : dotProduct (τ.faceCharacter l).val (σ.basis i)=0 := by
    have hh : ((dotProduct (τ.faceCharacter l).val (σ.basis i):ℤ):ℝ)=0 := by
      simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using h
    exact_mod_cast hh
  rw [neg_dotProduct,hz]
  simp

/-- A sufficiently large power of the face character clears the character inequalities. -/
theorem faceCharacter_clear (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) (m : σ.characterMonoid) :
    ∃ k : ℕ, m.val+k • (τ.faceCharacter l).val ∈ τ.characterMonoid := by
  classical
  let k : ℕ := ∑ i, (dotProduct m.val (τ.basis i)).natAbs
  refine ⟨k,?_⟩
  intro i hi
  rw [add_dotProduct,smul_dotProduct,τ.faceCharacter_pair]
  by_cases hz : l (fun j => (τ.basis i j:ℝ))=0
  · rw [if_neg (by simp [hz]),smul_zero,add_zero]
    have hv : (fun j => (τ.basis i j:ℝ)) ∈ σ.realCone := by
      rw [he]
      exact ⟨τ.ray_mem i hi,hz⟩
    have hp := σ.character_nonneg m _ hv
    have hh : (0:ℝ) ≤ ((dotProduct m.val (τ.basis i):ℤ):ℝ) := by
      simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using hp
    exact_mod_cast hh
  · rw [if_pos ⟨hi,hz⟩,nsmul_eq_mul,mul_one]
    have hk : (dotProduct m.val (τ.basis i)).natAbs ≤ k := by
      change (dotProduct m.val (τ.basis i)).natAbs ≤ ∑ j, (dotProduct m.val (τ.basis j)).natAbs
      exact Finset.single_le_sum (f := fun j => (dotProduct m.val (τ.basis j)).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hk' : ((dotProduct m.val (τ.basis i)).natAbs:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk
    have ha : -(dotProduct m.val (τ.basis i)) ≤ ((dotProduct m.val (τ.basis i)).natAbs:ℤ) := by
      simpa only [Int.natCast_natAbs] using neg_le_abs (dotProduct m.val (τ.basis i))
    omega

/-- The inclusion of the character monoids associated with a face. -/
def faceMonoidMap (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    Multiplicative τ.characterMonoid →* Multiplicative σ.characterMonoid where
  toFun m := Multiplicative.ofAdd ⟨m.toAdd.val,σ.characterMonoid_antitone τ h m.toAdd.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A face character becomes a unit on the face. -/
theorem faceCharacter_isUnit (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    IsUnit (σ.faceMonoidMap τ ⟨l,hl,he⟩ (Multiplicative.ofAdd (τ.faceCharacter l))) := by
  let m : Multiplicative σ.characterMonoid :=
    Multiplicative.ofAdd ⟨-(τ.faceCharacter l).val,σ.negativeFaceCharacter_mem τ l hl he⟩
  apply IsUnit.of_mul_eq_one m
  apply Subtype.ext
  change (τ.faceCharacter l).val + -(τ.faceCharacter l).val = (0:Fin n → ℤ)
  exact add_neg_cancel _

/-- Restricting characters to a face localizes at its complementary character. -/
def faceLocalization (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    (Submonoid.powers (Multiplicative.ofAdd (τ.faceCharacter l))).LocalizationMap
      (Multiplicative σ.characterMonoid) where
  toMulHom := (σ.faceMonoidMap τ ⟨l,hl,he⟩).toMulHom
  isLocalizationMap := {
    map_units := by
      intro y
      obtain ⟨k,hk⟩ := y.property
      change IsUnit (σ.faceMonoidMap τ ⟨l,hl,he⟩ y.val)
      rw [← hk,map_pow]
      exact (σ.faceCharacter_isUnit τ l hl he).pow k
    surj := by
      intro z
      obtain ⟨k,hk⟩ := σ.faceCharacter_clear τ l hl he z.toAdd
      refine ⟨⟨Multiplicative.ofAdd ⟨z.toAdd.val+k • (τ.faceCharacter l).val,hk⟩,
        ⟨Multiplicative.ofAdd (τ.faceCharacter l) ^ k,⟨k,rfl⟩⟩⟩,?_⟩
      change z * σ.faceMonoidMap τ ⟨l,hl,he⟩ (Multiplicative.ofAdd (τ.faceCharacter l)^k) =
        σ.faceMonoidMap τ ⟨l,hl,he⟩ (Multiplicative.ofAdd ⟨z.toAdd.val+k • (τ.faceCharacter l).val,hk⟩)
      rw [← ofAdd_nsmul]
      apply Subtype.ext
      rfl
    exists_of_eq := by
      intro x y hxy
      refine ⟨1,?_⟩
      suffices x=y by simpa using this
      apply Subtype.ext
      exact congrArg (fun z : Multiplicative σ.characterMonoid => z.toAdd.val) hxy }

/-- The principal open set of characters which do not vanish on the omitted rays. -/
def facePrincipalOpen (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    TopologicalSpace.Opens τ.characterPoint :=
  ⟨{p | p (Multiplicative.ofAdd (τ.faceCharacter l))≠0},
    isOpen_ne_fun ((continuous_apply _).comp continuous_induced_dom) continuous_const⟩

/-- Evaluation on every denominator is a unit on the principal open set. -/
theorem facePrincipalOpen_units (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (p : τ.facePrincipalOpen l)
    (y : Submonoid.powers (Multiplicative.ofAdd (τ.faceCharacter l))) : IsUnit (p.val y.val) := by
  obtain ⟨k,hk⟩ := y.property
  rw [← hk,map_pow]
  exact (isUnit_iff_ne_zero.mpr p.property).pow k

/-- A character on the principal open set extends uniquely to the face. -/
def faceExtension (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0})
    (p : τ.facePrincipalOpen l) : σ.characterPoint :=
  (σ.faceLocalization τ l hl he).lift (τ.facePrincipalOpen_units l p)

/-- The extension agrees with each original character. -/
theorem faceExtension_restrict (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) (p : τ.facePrincipalOpen l) :
    σ.faceEmbedding τ ⟨l,hl,he⟩ (σ.faceExtension τ l hl he p)=p.val := by
  apply MonoidHom.ext
  intro m
  exact (σ.faceLocalization τ l hl he).lift_eq (τ.facePrincipalOpen_units l p) m

/-- The restricted character is nonzero on the denominator. -/
theorem faceEmbedding_nonzero (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) (p : σ.characterPoint) :
    σ.faceEmbedding τ ⟨l,hl,he⟩ p (Multiplicative.ofAdd (τ.faceCharacter l))≠0 :=
  (isUnit_iff_ne_zero.mp ((σ.faceCharacter_isUnit τ l hl he).map p))

/-- Extending the restriction recovers the character on the face. -/
theorem faceExtension_embedding (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) (p : σ.characterPoint) :
    σ.faceExtension τ l hl he
      ⟨σ.faceEmbedding τ ⟨l,hl,he⟩ p,σ.faceEmbedding_nonzero τ l hl he p⟩=p := by
  exact (σ.faceLocalization τ l hl he).lift_unique _ (fun m => rfl)

/-- Restriction of characters is continuous in the evaluation topologies. -/
theorem faceEmbedding_continuous (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    Continuous (σ.faceEmbedding τ h) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  exact (continuous_apply (σ.faceMonoidMap τ h m)).comp continuous_induced_dom

/-- Extending a character is continuous on the principal open set. -/
theorem faceExtension_continuous (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    Continuous (σ.faceExtension τ l hl he) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  let f := σ.faceLocalization τ l hl he
  have hnum : Continuous (fun p : τ.facePrincipalOpen l => p.val (f.sec m).1) :=
    ((continuous_apply _).comp continuous_induced_dom).comp continuous_subtype_val
  have hden : Continuous (fun p : τ.facePrincipalOpen l => p.val (f.sec m).2) :=
    ((continuous_apply _).comp continuous_induced_dom).comp continuous_subtype_val
  have hformula : (fun p : τ.facePrincipalOpen l => σ.faceExtension τ l hl he p m) =
      (fun p : τ.facePrincipalOpen l => p.val (f.sec m).1 / p.val (f.sec m).2) := by
    funext p
    apply (eq_div_iff (isUnit_iff_ne_zero.mp (τ.facePrincipalOpen_units l p _))).mpr
    exact f.lift_mul_right (τ.facePrincipalOpen_units l p) m
  change Continuous (fun p : τ.facePrincipalOpen l => σ.faceExtension τ l hl he p m)
  rw [hformula]
  exact hnum.div hden (fun p => isUnit_iff_ne_zero.mp (τ.facePrincipalOpen_units l p _))

/-- Character restriction identifies a face chart with a principal open subspace. -/
def faceHomeomorph (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    σ.characterPoint ≃ₜ τ.facePrincipalOpen l where
  toFun p := ⟨σ.faceEmbedding τ ⟨l,hl,he⟩ p,σ.faceEmbedding_nonzero τ l hl he p⟩
  invFun := σ.faceExtension τ l hl he
  left_inv := σ.faceExtension_embedding τ l hl he
  right_inv p := Subtype.ext (σ.faceExtension_restrict τ l hl he p)
  continuous_toFun := (σ.faceEmbedding_continuous τ ⟨l,hl,he⟩).subtype_mk _
  continuous_invFun := σ.faceExtension_continuous τ l hl he

/-- Face restriction is an open embedding of character spaces. -/
theorem faceEmbedding_isOpenEmbedding (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    IsOpenEmbedding (σ.faceEmbedding τ h) := by
  obtain ⟨l,hl,he⟩ := h
  exact (τ.facePrincipalOpen l).isOpenEmbedding'.comp
    (σ.faceHomeomorph τ l hl he).isOpenEmbedding

/-- Evaluation of an integral character is holomorphic in the affine chart. -/
theorem characterEvaluation_holomorphic (σ : SmoothCone n) (m : σ.characterMonoid) :
    Hol σ.atlas.charts (inferInstance : ChartedSpace ℂ ℂ)
      (fun p => p (Multiplicative.ofAdd m)) := by
  letI := σ.atlas.charts
  let f : (Fin n → ℂ) → ℂ := fun z => ∏ i, z i ^ dotProduct m.val (σ.basis i)
  have hmon : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) 1 f σ.smoothChartOpen := by
    apply ContDiffOn.contMDiffOn
    intro z hz
    have hA : AnalyticAt ℂ f z := by
      apply Finset.analyticAt_fun_prod
      intro i hi
      by_cases hd : σ.dimension ≤ i.val
      · exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).zpow (hz i hd)
      · exact ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).zpow_nonneg
          (m.property i (by omega))
    exact hA.contDiffAt.contDiffWithinAt
  have hc := (ComplexManifold.holomorphic_on_open_iff σ.smoothChartOpen f).mp hmon
  have hh := hc.comp σ.coordinateHomeomorph_biholomorphic.1
  apply hh.congr
  intro p
  change p (Multiplicative.ofAdd m) = σ.coordinateHomeomorph.symm (σ.coordinateHomeomorph p) (Multiplicative.ofAdd m)
  rw [Homeomorph.symm_apply_apply]

/-- Face restriction is holomorphic between the affine toric charts. -/
theorem faceEmbedding_Hol (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    Hol σ.atlas.charts τ.atlas.charts (σ.faceEmbedding τ h) := by
  letI := σ.atlas.charts
  letI := τ.atlas.charts
  have hc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1
      (fun p => τ.coordinateHomeomorph (σ.faceEmbedding τ h p)) := by
    apply (ComplexManifold.holomorphic_into_open_iff τ.smoothChartOpen _).mpr
    apply contMDiff_pi_space.mpr
    intro i
    exact σ.characterEvaluation_holomorphic
      ⟨(τ.characterCoordinate i).val,σ.characterMonoid_antitone τ h (τ.characterCoordinate i).property⟩
  have hh := τ.coordinateHomeomorph_biholomorphic.2.comp hc
  apply hh.congr
  intro p
  exact (τ.coordinateHomeomorph.symm_apply_apply (σ.faceEmbedding τ h p)).symm

theorem faceEmbedding_holomorphic (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    IsOpenEmbedding (faceEmbedding σ τ h) ∧ Hol σ.atlas.charts τ.atlas.charts (faceEmbedding σ τ h) :=
  ⟨σ.faceEmbedding_isOpenEmbedding τ h,σ.faceEmbedding_Hol τ h⟩

/-- A supporting functional is nonnegative if it is nonnegative on the generating rays. -/
theorem linear_nonneg (σ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ i : Fin n, i.val < σ.dimension → 0 ≤ l (fun j => (σ.basis i j:ℝ)))
    (v : Fin n → ℝ) (hv : v ∈ σ.realCone) : 0 ≤ l v := by
  obtain ⟨t,ht,hs,rfl⟩ := hv
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i hi
  rw [map_smul,smul_eq_mul]
  by_cases hd : i.val < σ.dimension
  · exact mul_nonneg (ht i) (hl i hd)
  · rw [hs i (by omega),zero_mul]

/-- Every cone is a face of itself. -/
theorem IsFace.refl (σ : SmoothCone n) : σ.IsFace σ :=
  ⟨0,fun _ _ => le_rfl,by ext v; simp⟩

/-- A face is contained in its ambient cone. -/
theorem IsFace.subset {σ τ : SmoothCone n} (h : σ.IsFace τ) : σ.realCone ⊆ τ.realCone := by
  obtain ⟨l,hl,he⟩ := h
  rw [he]
  exact Set.inter_subset_left

/-- Equality of real cones preserves the face relation on the left. -/
theorem IsFace.congr_left {σ σ' τ : SmoothCone n} (he : σ.realCone=σ'.realCone) :
    σ.IsFace τ ↔ σ'.IsFace τ := by
  simp only [IsFace,he]

/-- Equality of real cones preserves the face relation on the right. -/
theorem IsFace.congr_right {σ τ τ' : SmoothCone n} (he : τ.realCone=τ'.realCone) :
    σ.IsFace τ ↔ σ.IsFace τ' := by
  simp only [IsFace,he]

/-- A face of a face of a polyhedral cone is a face of that cone. -/
theorem IsFace.trans {σ τ υ : SmoothCone n} (hστ : σ.IsFace τ) (hτυ : τ.IsFace υ) :
    σ.IsFace υ := by
  classical
  obtain ⟨l,hl,hel⟩ := hστ
  obtain ⟨k,hk,hek⟩ := hτυ
  let c : ℝ := 1+∑ i : Fin n, |l (fun j => (υ.basis i j:ℝ)) / k (fun j => (υ.basis i j:ℝ))|
  let f := l+c • k
  have hc (i : Fin n) : -(l (fun j => (υ.basis i j:ℝ)) / k (fun j => (υ.basis i j:ℝ))) < c := by
    have hsum : |l (fun j => (υ.basis i j:ℝ)) / k (fun j => (υ.basis i j:ℝ))| ≤
        ∑ r : Fin n, |l (fun j => (υ.basis r j:ℝ)) / k (fun j => (υ.basis r j:ℝ))| :=
      Finset.single_le_sum (f := fun r : Fin n =>
        |l (fun j => (υ.basis r j:ℝ)) / k (fun j => (υ.basis r j:ℝ))|)
        (fun r _ => abs_nonneg _) (Finset.mem_univ i)
    have ha := neg_le_abs (l (fun j => (υ.basis i j:ℝ)) / k (fun j => (υ.basis i j:ℝ)))
    dsimp [c]
    linarith
  have hstrict (i : Fin n) (hi : i.val < υ.dimension)
      (hki : k (fun j => (υ.basis i j:ℝ)) ≠ 0) :
      0 < f (fun j => (υ.basis i j:ℝ)) := by
    have hkpos := lt_of_le_of_ne (hk _ (υ.ray_mem i hi)) (Ne.symm hki)
    have hmul := (div_lt_iff₀ hkpos).mp (show -l (fun j => (υ.basis i j:ℝ)) /
      k (fun j => (υ.basis i j:ℝ)) < c by simpa only [neg_div] using hc i)
    change 0 < l _+c*k _
    linarith
  have hf (i : Fin n) (hi : i.val < υ.dimension) : 0 ≤ f (fun j => (υ.basis i j:ℝ)) := by
    by_cases hki : k (fun j => (υ.basis i j:ℝ))=0
    · have hv : (fun j => (υ.basis i j:ℝ)) ∈ τ.realCone := by
        rw [hek]
        exact ⟨υ.ray_mem i hi,hki⟩
      have hp := hl _ hv
      simpa only [f,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hki,mul_zero,add_zero] using hp
    · exact (hstrict i hi hki).le
  refine ⟨f,υ.linear_nonneg f hf,?_⟩
  ext v
  constructor
  · intro hv
    have ht : v ∈ τ.realCone := by rw [hel] at hv; exact hv.1
    have hkv : k v=0 := by rw [hek] at ht; exact ht.2
    have hlv : l v=0 := by rw [hel] at hv; exact hv.2
    refine ⟨?_,?_⟩
    · rw [hek] at ht
      exact ht.1
    · change l v+c*k v=0
      rw [hkv,hlv]; ring
  · rintro ⟨hv,hfv⟩
    obtain ⟨t,ht,hs,hv'⟩ := hv
    have hzero : ∀ i : Fin n, t i * f (fun j => (υ.basis i j:ℝ))=0 := by
      have hn : ∀ i : Fin n, 0 ≤ t i * f (fun j => (υ.basis i j:ℝ)) := by
        intro i
        by_cases hi : i.val < υ.dimension
        · exact mul_nonneg (ht i) (hf i hi)
        · rw [hs i (by omega),zero_mul]
      have hsum : ∑ i, t i * f (fun j => (υ.basis i j:ℝ))=0 := by
        simpa only [hv',map_sum,map_smul,smul_eq_mul] using hfv
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum i (Finset.mem_univ i)
    have hkv : k v=0 := by
      rw [hv',map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_smul,smul_eq_mul]
      by_cases hd : i.val < υ.dimension
      · by_cases hki : k (fun j => (υ.basis i j:ℝ))=0
        · rw [hki,mul_zero]
        · rw [(mul_eq_zero.mp (hzero i)).resolve_right (ne_of_gt (hstrict i hd hki)),zero_mul]
      · rw [hs i (by omega),zero_mul]
    rw [hel]
    refine ⟨?_,?_⟩
    · rw [hek]
      exact ⟨⟨t,ht,hs,hv'⟩,hkv⟩
    · change l v+c*k v=0 at hfv
      simpa only [hkv,mul_zero,add_zero] using hfv

/-- The intersection of two exposed faces is an exposed face. -/
theorem IsFace.inter {σ τ υ κ : SmoothCone n} (hσ : σ.IsFace υ) (hτ : τ.IsFace υ)
    (he : κ.realCone=σ.realCone ∩ τ.realCone) : κ.IsFace υ := by
  obtain ⟨l,hl,hel⟩ := hσ
  obtain ⟨k,hk,hek⟩ := hτ
  refine ⟨l+k,fun v hv => add_nonneg (hl v hv) (hk v hv),?_⟩
  rw [he,hel,hek]
  ext v
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,LinearMap.add_apply]
  constructor
  · rintro ⟨⟨hv,hlv⟩,_,hkv⟩
    exact ⟨hv,by rw [hlv,hkv]; ring⟩
  · rintro ⟨hv,h⟩
    have hzero := (add_eq_zero_iff_of_nonneg (hl v hv) (hk v hv)).mp h
    exact ⟨⟨hv,hzero.1⟩,hv,hzero.2⟩

/-- A face character is nonzero exactly when its coordinate factors are nonzero. -/
theorem faceCharacter_nonzero_iff (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (p : τ.characterPoint) :
    p (Multiplicative.ofAdd (τ.faceCharacter l))≠0 ↔
      ∀ i : Fin n, i.val < τ.dimension → l (fun j => (τ.basis i j:ℝ))≠0 →
        p (Multiplicative.ofAdd (τ.characterCoordinate i))≠0 := by
  classical
  have he : p (Multiplicative.ofAdd (τ.faceCharacter l)) = ∏ i : Fin n,
      if i.val < τ.dimension ∧ l (fun j => (τ.basis i j:ℝ))≠0
      then p (Multiplicative.ofAdd (τ.characterCoordinate i)) else 1 := by
    simp only [faceCharacter,ofAdd_sum,map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp_all
  rw [he,Finset.prod_ne_zero_iff]
  constructor
  · intro h i hi hl
    simpa [hi,hl] using h i (Finset.mem_univ i)
  · intro h i hi
    split_ifs with hd
    · exact h i hd.1 hd.2
    · exact one_ne_zero

/-- The image of a face chart is determined by its nonzero ray coordinates. -/
theorem mem_range_faceEmbedding (σ τ : SmoothCone n) (h : σ.IsFace τ) (p : τ.characterPoint) :
    p ∈ Set.range (σ.faceEmbedding τ h) ↔
      ∀ i : Fin n, i.val < τ.dimension → (fun j => (τ.basis i j:ℝ)) ∉ σ.realCone →
        p (Multiplicative.ofAdd (τ.characterCoordinate i))≠0 := by
  obtain ⟨l,hl,he⟩ := h
  have hr : p ∈ Set.range (σ.faceEmbedding τ ⟨l,hl,he⟩) ↔
      p (Multiplicative.ofAdd (τ.faceCharacter l))≠0 := by
    constructor
    · rintro ⟨q,rfl⟩
      exact σ.faceEmbedding_nonzero τ l hl he q
    · intro hp
      exact ⟨σ.faceExtension τ l hl he ⟨p,hp⟩,σ.faceExtension_restrict τ l hl he ⟨p,hp⟩⟩
  rw [hr,τ.faceCharacter_nonzero_iff]
  have hmem (i : Fin n) (hi : i.val < τ.dimension) :
      (fun j => (τ.basis i j:ℝ)) ∈ σ.realCone ↔ l (fun j => (τ.basis i j:ℝ))=0 := by
    rw [he]
    simp only [Set.mem_setOf_eq,τ.ray_mem i hi,true_and]
  constructor <;> intro hh i hi hn <;> exact hh i hi (by simpa only [hmem i hi] using hn)

/-- Intersecting faces intersects the images of their affine charts. -/
theorem faceEmbedding_range_inter {σ τ υ κ : SmoothCone n} (hσ : σ.IsFace υ) (hτ : τ.IsFace υ)
    (he : κ.realCone=σ.realCone ∩ τ.realCone) :
    Set.range (κ.faceEmbedding υ (hσ.inter hτ he)) =
      Set.range (σ.faceEmbedding υ hσ) ∩ Set.range (τ.faceEmbedding υ hτ) := by
  ext p
  simp only [Set.mem_inter_iff,mem_range_faceEmbedding]
  constructor
  · intro hp
    constructor
    · intro i hi hn
      apply hp i hi
      rw [he]
      exact fun hv => hn hv.1
    · intro i hi hn
      apply hp i hi
      rw [he]
      exact fun hv => hn hv.2
  · rintro ⟨hp,hq⟩ i hi hn
    rw [he] at hn
    by_cases hv : (fun j => (υ.basis i j:ℝ)) ∈ σ.realCone
    · exact hq i hi (fun hτ => hn ⟨hv,hτ⟩)
    · exact hp i hi hv

/-- Equal character points in two face charts lift to their common face. -/
theorem faceEmbedding_common_lift {σ τ υ κ : SmoothCone n}
    (hσ : σ.IsFace υ) (hτ : τ.IsFace υ) (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ)
    (he : κ.realCone=σ.realCone ∩ τ.realCone)
    (p : σ.characterPoint) (q : τ.characterPoint)
    (hpq : σ.faceEmbedding υ hσ p=τ.faceEmbedding υ hτ q) :
    ∃ x : κ.characterPoint, κ.faceEmbedding σ hκσ x=p ∧ κ.faceEmbedding τ hκτ x=q := by
  have hm : σ.faceEmbedding υ hσ p ∈ Set.range (κ.faceEmbedding υ (hσ.inter hτ he)) := by
    rw [faceEmbedding_range_inter hσ hτ he]
    exact ⟨⟨p,rfl⟩,⟨q,hpq.symm⟩⟩
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,?_,?_⟩
  · apply (σ.faceEmbedding_isOpenEmbedding υ hσ).injective
    rw [κ.faceEmbedding_comp σ υ hκσ hσ (hσ.inter hτ he)]
    exact hx
  · apply (τ.faceEmbedding_isOpenEmbedding υ hτ).injective
    rw [κ.faceEmbedding_comp τ υ hκτ hτ (hσ.inter hτ he)]
    exact hx.trans hpq

/-- Restriction along the reflexive face is the identity. -/
theorem faceEmbedding_refl (σ : SmoothCone n) (p : σ.characterPoint) :
    σ.faceEmbedding σ (IsFace.refl σ) p=p := by
  apply MonoidHom.ext
  intro m
  rfl

/-- The character extension is holomorphic on its principal open domain. -/
theorem faceExtension_holomorphic (σ τ : SmoothCone n)
    (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ τ.realCone, 0 ≤ l v)
    (he : σ.realCone={v ∈ τ.realCone | l v=0}) :
    letI := τ.atlas.charts
    Hol (inferInstance : ChartedSpace (Fin n → ℂ) (τ.facePrincipalOpen l)) σ.atlas.charts
      (σ.faceExtension τ l hl he) := by
  letI := τ.atlas.charts
  letI := σ.atlas.charts
  have hc : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1
      (fun p => σ.coordinateHomeomorph (σ.faceExtension τ l hl he p)) := by
    apply (ComplexManifold.holomorphic_into_open_iff σ.smoothChartOpen _).mpr
    apply contMDiff_pi_space.mpr
    intro i
    let f := σ.faceLocalization τ l hl he
    let m := Multiplicative.ofAdd (σ.characterCoordinate i)
    have hnum : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) 1
        (fun p : τ.facePrincipalOpen l => p.val (f.sec m).1) :=
      (τ.characterEvaluation_holomorphic (f.sec m).1.toAdd).comp contMDiff_subtype_val
    have hden : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) 1
        (fun p : τ.facePrincipalOpen l => p.val (f.sec m).2) :=
      (τ.characterEvaluation_holomorphic (f.sec m).2.val.toAdd).comp contMDiff_subtype_val
    have hh := hnum.div₀ hden (fun p => isUnit_iff_ne_zero.mp (τ.facePrincipalOpen_units l p _))
    apply hh.congr
    intro p
    change σ.faceExtension τ l hl he p m = p.val (f.sec m).1 / p.val (f.sec m).2
    exact (eq_div_iff (isUnit_iff_ne_zero.mp (τ.facePrincipalOpen_units l p _))).mpr
      (f.lift_mul_right (τ.facePrincipalOpen_units l p) m)
  have hh := σ.coordinateHomeomorph_biholomorphic.2.comp hc
  apply hh.congr
  intro p
  exact (σ.coordinateHomeomorph.symm_apply_apply (σ.faceExtension τ l hl he p)).symm

/-- A face inclusion is a holomorphic local diffeomorphism. -/
theorem faceEmbedding_localDiffeomorph (σ τ : SmoothCone n) (h : σ.IsFace τ) :
    letI := σ.atlas.charts
    letI := τ.atlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 (σ.faceEmbedding τ h) := by
  letI := σ.atlas.charts
  letI := τ.atlas.charts
  letI := σ.atlas.manifold
  letI := τ.atlas.manifold
  obtain ⟨l,hl,he⟩ := h
  let d : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      σ.characterPoint (τ.facePrincipalOpen l) 1 := {
    toEquiv := (σ.faceHomeomorph τ l hl he).toEquiv
    contMDiff_toFun := (ComplexManifold.holomorphic_into_open_iff (τ.facePrincipalOpen l) _).mpr
      (σ.faceEmbedding_Hol τ ⟨l,hl,he⟩)
    contMDiff_invFun := σ.faceExtension_holomorphic τ l hl he }
  intro p
  obtain ⟨Φ,hp,hΦ⟩ := ComplexManifold.open_inclusion (E := Fin n → ℂ) (τ.facePrincipalOpen l) (d p)
  refine ⟨d.toPartialDiffeomorph.trans Φ,⟨trivial,hp⟩,?_⟩
  intro q hq
  exact hΦ hq.2

end SmoothCone

structure SmoothFan (n : ℕ) (ι : Type uI) where
  cone : ι → SmoothCone n
  injective : Function.Injective (fun i => (cone i).realCone)
  faces : ∀ i, ∀ τ : SmoothCone n, τ.IsFace (cone i) → ∃ j, (cone j).realCone=τ.realCone
  intersections : ∀ i j, ∃ k, (cone k).IsFace (cone i) ∧ (cone k).IsFace (cone j) ∧
    (cone k).realCone=(cone i).realCone ∩ (cone j).realCone
variable {n : ℕ} {ι : Type uI} (fan : SmoothFan n ι)
def fanGluingRelation : Setoid ((i : ι) × (fan.cone i).characterPoint) where
  r p q := ∃ k : ι, ∃ hi : (fan.cone k).IsFace (fan.cone p.1),
    ∃ hj : (fan.cone k).IsFace (fan.cone q.1), ∃ x : (fan.cone k).characterPoint,
      (fan.cone k).faceEmbedding (fan.cone p.1) hi x=p.2 ∧
      (fan.cone k).faceEmbedding (fan.cone q.1) hj x=q.2
  iseqv := {
    refl := by
      intro p
      exact ⟨p.1,SmoothCone.IsFace.refl _,SmoothCone.IsFace.refl _,p.2,
        SmoothCone.faceEmbedding_refl _ _,SmoothCone.faceEmbedding_refl _ _⟩
    symm := by
      rintro p q ⟨k,hi,hj,x,hx,hy⟩
      exact ⟨k,hj,hi,x,hy,hx⟩
    trans := by
      rintro p q r ⟨k,hki,hkj,x,hx,hy⟩ ⟨l,hlj,hlr,y,hy',hz⟩
      obtain ⟨m,hmk,hml,hm⟩ := fan.intersections k l
      obtain ⟨z,hzk,hzl⟩ := SmoothCone.faceEmbedding_common_lift hkj hlj hmk hml hm x y
        (hy.trans hy'.symm)
      refine ⟨m,hmk.trans hki,hml.trans hlr,z,?_,?_⟩
      · rw [← SmoothCone.faceEmbedding_comp _ _ _ hmk hki (hmk.trans hki),hzk]
        exact hx
      · rw [← SmoothCone.faceEmbedding_comp _ _ _ hml hlr (hml.trans hlr),hzl]
        exact hz }
def ToricFanSpace := Quotient (fanGluingRelation fan)
instance toricFanTopology : TopologicalSpace (ToricFanSpace fan) :=
  inferInstanceAs (TopologicalSpace (Quotient (fanGluingRelation fan)))
def toricChartMap (i : ι) (p : (fan.cone i).characterPoint) : ToricFanSpace fan := Quotient.mk _ ⟨i,p⟩

/-- Every point of the glued space has a character representative. -/
theorem toricChartMap_surjective (x : ToricFanSpace fan) : ∃ i p, toricChartMap fan i p=x := by
  induction x using Quotient.inductionOn with
  | h p => exact ⟨p.1,p.2,rfl⟩

/-- A chart map does not identify distinct character points. -/
theorem toricChartMap_injective (i : ι) : Function.Injective (toricChartMap fan i) := by
  intro p q hpq
  obtain ⟨k,hi,hj,x,hx,hy⟩ := Quotient.exact hpq
  exact hx.symm.trans hy

/-- Each chart map is continuous for the quotient topology. -/
theorem toricChartMap_continuous (i : ι) : Continuous (toricChartMap fan i) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- A face remains a face in every intermediate cone containing it. -/
theorem SmoothCone.IsFace.intermediate {σ τ υ : SmoothCone n} (h : σ.IsFace υ)
    (hστ : σ.realCone ⊆ τ.realCone) (hτυ : τ.realCone ⊆ υ.realCone) : σ.IsFace τ := by
  obtain ⟨l,hl,he⟩ := h
  refine ⟨l,fun v hv => hl v (hτυ hv),?_⟩
  ext v
  constructor
  · intro hv
    exact ⟨hστ hv,by rw [he] at hv; exact hv.2⟩
  · rintro ⟨hv,hzero⟩
    rw [he]
    exact ⟨hτυ hv,hzero⟩

/-- Equality in the glued space is exactly equality through the intersection chart. -/
theorem toricChartMap_eq_iff (i j k : ι) (hi : (fan.cone k).IsFace (fan.cone i))
    (hj : (fan.cone k).IsFace (fan.cone j))
    (hk : (fan.cone k).realCone=(fan.cone i).realCone ∩ (fan.cone j).realCone)
    (p : (fan.cone i).characterPoint) (q : (fan.cone j).characterPoint) :
    toricChartMap fan i p=toricChartMap fan j q ↔
      ∃ x : (fan.cone k).characterPoint,
        (fan.cone k).faceEmbedding (fan.cone i) hi x=p ∧
        (fan.cone k).faceEmbedding (fan.cone j) hj x=q := by
  constructor
  · intro hpq
    obtain ⟨l,hli,hlj,y,hy,hz⟩ := Quotient.exact hpq
    have hlk : (fan.cone l).IsFace (fan.cone k) := hli.intermediate
      (by intro v hv; rw [hk]; exact ⟨hli.subset hv,hlj.subset hv⟩) hi.subset
    refine ⟨(fan.cone l).faceEmbedding (fan.cone k) hlk y,?_,?_⟩
    · rw [SmoothCone.faceEmbedding_comp _ _ _ hlk hi hli]
      exact hy
    · rw [SmoothCone.faceEmbedding_comp _ _ _ hlk hj hlj]
      exact hz
  · rintro ⟨x,hx,hy⟩
    exact Quotient.sound ⟨k,hi,hj,x,hx,hy⟩

/-- Pulling back a chart image gives the open overlap defined by the common face. -/
theorem toricChartMap_preimage_image (i j k : ι) (hi : (fan.cone k).IsFace (fan.cone i))
    (hj : (fan.cone k).IsFace (fan.cone j))
    (hk : (fan.cone k).realCone=(fan.cone i).realCone ∩ (fan.cone j).realCone)
    (S : Set (fan.cone i).characterPoint) :
    toricChartMap fan j ⁻¹' (toricChartMap fan i '' S) =
      (fan.cone k).faceEmbedding (fan.cone j) hj ''
        ((fan.cone k).faceEmbedding (fan.cone i) hi ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨p,hp,hpq⟩
    obtain ⟨x,hx,hy⟩ := (toricChartMap_eq_iff fan i j k hi hj hk p q).mp hpq
    refine ⟨x,?_,hy⟩
    change (fan.cone k).faceEmbedding (fan.cone i) hi x ∈ S
    rw [hx]
    exact hp
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(fan.cone k).faceEmbedding (fan.cone i) hi x,hx,
      Quotient.sound ⟨k,hi,hj,x,rfl,rfl⟩⟩

/-- The quotient topology makes each affine character chart open. -/
theorem toricChartMap_isOpenMap (i : ι) : IsOpenMap (toricChartMap fan i) := by
  intro S hS
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro j
  change IsOpen (toricChartMap fan j ⁻¹' (toricChartMap fan i '' S))
  obtain ⟨k,hi,hj,hk⟩ := fan.intersections i j
  rw [toricChartMap_preimage_image fan i j k hi hj hk]
  exact ((fan.cone k).faceEmbedding_isOpenEmbedding (fan.cone j) hj).isOpenMap _
    (hS.preimage ((fan.cone k).faceEmbedding_continuous (fan.cone i) hi))

/-- Each affine character chart is topologically embedded as an open subspace. -/
theorem toricChartMap_isOpenEmbedding (i : ι) : IsOpenEmbedding (toricChartMap fan i) :=
  .of_continuous_injective_isOpenMap (toricChartMap_continuous fan i)
    (toricChartMap_injective fan i) (toricChartMap_isOpenMap fan i)

/-- The smooth coordinate domain has the unit point. -/
theorem SmoothCone.smoothChartOpen_nonempty (σ : SmoothCone n) : Nonempty σ.smoothChartOpen :=
  ⟨⟨fun _ => 1,fun _ _ => one_ne_zero⟩⟩

/-- An affine toric coordinate chart with its literal complex coordinate domain. -/
def SmoothCone.affineCoordinateChart (σ : SmoothCone n) : OpenPartialHomeomorph σ.characterPoint (Fin n → ℂ) :=
  σ.coordinateHomeomorph.toOpenPartialHomeomorph.trans
    (σ.smoothChartOpen.openPartialHomeomorphSubtypeCoe σ.smoothChartOpen_nonempty)

/-- The coordinate chart is defined on the entire character space. -/
theorem SmoothCone.affineCoordinateChart_source (σ : SmoothCone n) :
    σ.affineCoordinateChart.source=Set.univ := by
  simp [affineCoordinateChart]

/-- The target of the coordinate chart is its smooth coordinate domain. -/
theorem SmoothCone.affineCoordinateChart_target (σ : SmoothCone n) :
    σ.affineCoordinateChart.target=σ.smoothChartOpen := by
  simp [affineCoordinateChart]

/-- The coordinate chart evaluates the coordinate characters. -/
theorem SmoothCone.affineCoordinateChart_apply (σ : SmoothCone n) (p : σ.characterPoint) :
    σ.affineCoordinateChart p=(σ.coordinateHomeomorph p).val := rfl

def toricChartPartialHomeomorph (i : ι) : OpenPartialHomeomorph (ToricFanSpace fan) (Fin n → ℂ) :=
  ((fan.cone i).affineCoordinateChart).lift_openEmbedding (toricChartMap_isOpenEmbedding fan i)

/-- The lifted affine chart has the expected source, target, and coordinate values. -/
theorem toricChartPartialHomeomorph_topology (i : ι) :
    (toricChartPartialHomeomorph fan i).source=Set.range (toricChartMap fan i) ∧
    (toricChartPartialHomeomorph fan i).target=(fan.cone i).smoothChartOpen ∧
    (∀ p, toricChartPartialHomeomorph fan i (toricChartMap fan i p)=((fan.cone i).coordinateHomeomorph p).val) := by
  refine ⟨?_,?_,?_⟩
  · simp [toricChartPartialHomeomorph,OpenPartialHomeomorph.lift_openEmbedding_source,
      SmoothCone.affineCoordinateChart_source,Set.image_univ]
  · exact ((fan.cone i).affineCoordinateChart.lift_openEmbedding_target _).trans
      (fan.cone i).affineCoordinateChart_target
  · intro p
    exact ((fan.cone i).affineCoordinateChart.lift_openEmbedding_apply _).trans
      ((fan.cone i).affineCoordinateChart_apply p)

/-- The lifted charts cover the glued space. -/
theorem toricChartPartialHomeomorph_covered (x : ToricFanSpace fan) :
    ∃ i, x ∈ (toricChartPartialHomeomorph fan i).source := by
  obtain ⟨i,p,rfl⟩ := toricChartMap_surjective fan x
  refine ⟨i,?_⟩
  rw [(toricChartPartialHomeomorph_topology fan i).1]
  exact Set.mem_range_self p

/-- Composing holomorphic local diffeomorphisms gives a local diffeomorphism. -/
theorem toric_localDiffeomorph_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f x)
    (hg : IsLocalDiffeomorphAt 𝓘(ℂ, F) 𝓘(ℂ, G) 1 g (f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, G) 1 (g ∘ f) x := by
  obtain ⟨Φ,hx,hΦ⟩ := hf
  obtain ⟨Ψ,hy,hΨ⟩ := hg
  refine ⟨Φ.trans Ψ,⟨hx,?_⟩,?_⟩
  · change Φ x ∈ Ψ.source
    rw [← hΦ hx]
    exact hy
  · intro y hy'
    change g (f y)=Ψ (Φ y)
    rw [hΦ hy'.1]
    exact hΨ hy'.2

/-- Affine character coordinates form a holomorphic local diffeomorphism to their open image. -/
theorem SmoothCone.coordinate_localDiffeomorph (σ : SmoothCone n) :
    letI := σ.atlas.charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1
      (fun p => (σ.coordinateHomeomorph p).val) := by
  letI := σ.atlas.charts
  let d : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) σ.characterPoint σ.smoothChartOpen 1 := {
    toEquiv := σ.coordinateHomeomorph.toEquiv
    contMDiff_toFun := σ.coordinateHomeomorph_biholomorphic.1
    contMDiff_invFun := σ.coordinateHomeomorph_biholomorphic.2 }
  intro p
  exact toric_localDiffeomorph_comp (d.isLocalDiffeomorph p)
    (ComplexManifold.open_inclusion σ.smoothChartOpen (d p))

/-- Transition functions agree with the coordinate maps from a common face. -/
theorem toric_transition_face (i j k : ι) (hi : (fan.cone k).IsFace (fan.cone i))
    (hj : (fan.cone k).IsFace (fan.cone j)) (p : (fan.cone k).characterPoint) :
    ((toricChartPartialHomeomorph fan i).symm.trans (toricChartPartialHomeomorph fan j))
      (((fan.cone i).coordinateHomeomorph ((fan.cone k).faceEmbedding (fan.cone i) hi p)).val) =
      ((fan.cone j).coordinateHomeomorph ((fan.cone k).faceEmbedding (fan.cone j) hj p)).val := by
  have heq : toricChartMap fan i ((fan.cone k).faceEmbedding (fan.cone i) hi p) =
      toricChartMap fan j ((fan.cone k).faceEmbedding (fan.cone j) hj p) :=
    Quotient.sound ⟨k,hi,hj,p,rfl,rfl⟩
  have hs : toricChartMap fan i ((fan.cone k).faceEmbedding (fan.cone i) hi p) ∈
      (toricChartPartialHomeomorph fan i).source := by
    rw [(toricChartPartialHomeomorph_topology fan i).1]
    exact Set.mem_range_self _
  rw [← (toricChartPartialHomeomorph_topology fan i).2.2]
  change toricChartPartialHomeomorph fan j ((toricChartPartialHomeomorph fan i).symm
    (toricChartPartialHomeomorph fan i _)) = _
  rw [(toricChartPartialHomeomorph fan i).left_inv hs,heq]
  exact (toricChartPartialHomeomorph_topology fan j).2.2 _

/-- The transitions between toric coordinate charts are holomorphic. -/
theorem toricChartPartialHomeomorph_transitions (i j : ι) :
    ContDiffOn ℂ 1 ((toricChartPartialHomeomorph fan i).symm.trans (toricChartPartialHomeomorph fan j))
      ((toricChartPartialHomeomorph fan i).symm.trans (toricChartPartialHomeomorph fan j)).source := by
  intro z hz
  let φ := toricChartPartialHomeomorph fan i
  let ψ := toricChartPartialHomeomorph fan j
  have hzi : φ.symm z ∈ φ.source := φ.map_target hz.1
  obtain ⟨p,hp⟩ : φ.symm z ∈ Set.range (toricChartMap fan i) := by
    simpa only [φ,(toricChartPartialHomeomorph_topology fan i).1] using hzi
  obtain ⟨q,hq⟩ : φ.symm z ∈ Set.range (toricChartMap fan j) := by
    have hh : φ.symm z ∈ ψ.source := hz.2
    rw [show ψ.source=Set.range (toricChartMap fan j) from (toricChartPartialHomeomorph_topology fan j).1] at hh
    exact hh
  obtain ⟨k,hi,hj,hk⟩ := fan.intersections i j
  obtain ⟨x,hx,hy⟩ := (toricChartMap_eq_iff fan i j k hi hj hk p q).mp (hp.trans hq.symm)
  letI := (fan.cone k).atlas.charts
  letI := (fan.cone i).atlas.charts
  letI := (fan.cone j).atlas.charts
  let f : (fan.cone k).characterPoint → (Fin n → ℂ) := fun p =>
    ((fan.cone i).coordinateHomeomorph ((fan.cone k).faceEmbedding (fan.cone i) hi p)).val
  let g : (fan.cone k).characterPoint → (Fin n → ℂ) := fun p =>
    ((fan.cone j).coordinateHomeomorph ((fan.cone k).faceEmbedding (fan.cone j) hj p)).val
  have hf : IsLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 f x :=
    toric_localDiffeomorph_comp
      (f := (fan.cone k).faceEmbedding (fan.cone i) hi)
      (g := fun p : (fan.cone i).characterPoint => ((fan.cone i).coordinateHomeomorph p).val)
      ((fan.cone k).faceEmbedding_localDiffeomorph (fan.cone i) hi x)
      ((fan.cone i).coordinate_localDiffeomorph _)
  have hg : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 g :=
    contMDiff_subtype_val.comp ((fan.cone j).coordinateHomeomorph_biholomorphic.1.comp
      ((fan.cone k).faceEmbedding_Hol (fan.cone j) hj))
  have he : ((φ.symm.trans ψ) ∘ f)=g := funext (toric_transition_face fan i j k hi hj)
  have hdiff : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1
      ((φ.symm.trans ψ) ∘ f) x := by rw [he]; exact hg x
  have hfx : f x=z := by
    dsimp [f]
    rw [hx,← (toricChartPartialHomeomorph_topology fan i).2.2 p,hp]
    exact φ.right_inv hz.1
  have hh := ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt hf hdiff
  rw [hfx] at hh
  exact hh.contDiffAt.contDiffWithinAt

def toricFanAtlas : Atlas (Fin n → ℂ) (ToricFanSpace fan) where
  charts := ComplexManifold.coverAtlas (toricChartPartialHomeomorph fan)
    (toricChartPartialHomeomorph_covered fan)
  manifold := ComplexManifold.coverAtlas_isManifold (toricChartPartialHomeomorph fan)
    (toricChartPartialHomeomorph_covered fan) (toricChartPartialHomeomorph_transitions fan)

theorem toricChartPartialHomeomorph_spec (i : ι) :
    (toricChartPartialHomeomorph fan i).source=Set.range (toricChartMap fan i) ∧
    (toricChartPartialHomeomorph fan i).target=(fan.cone i).smoothChartOpen ∧
    (∀ p, toricChartPartialHomeomorph fan i (toricChartMap fan i p)=((fan.cone i).coordinateHomeomorph p).val) ∧
    HolOn (toricFanAtlas fan).charts (inferInstance : ChartedSpace (Fin n → ℂ) (Fin n → ℂ))
      (toricChartPartialHomeomorph fan i) (toricChartPartialHomeomorph fan i).source ∧
    HolOn (inferInstance : ChartedSpace (Fin n → ℂ) (Fin n → ℂ)) (toricFanAtlas fan).charts
      (toricChartPartialHomeomorph fan i).symm (toricChartPartialHomeomorph fan i).target := by
  letI := (toricFanAtlas fan).charts
  letI := (toricFanAtlas fan).manifold
  have hm : toricChartPartialHomeomorph fan i ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) 1 (ToricFanSpace fan) :=
    (contDiffGroupoid 1 𝓘(ℂ, Fin n → ℂ)).subset_maximalAtlas ⟨i,rfl⟩
  exact ⟨(toricChartPartialHomeomorph_topology fan i).1,
    (toricChartPartialHomeomorph_topology fan i).2.1,
    (toricChartPartialHomeomorph_topology fan i).2.2,
    contMDiffOn_of_mem_maximalAtlas hm,contMDiffOn_symm_of_mem_maximalAtlas hm⟩

/-- A toric chart inclusion is a holomorphic local diffeomorphism. -/
theorem toricChartMap_localDiffeomorph (i : ι) :
    letI := (fan.cone i).atlas.charts
    letI := (toricFanAtlas fan).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) 1 (toricChartMap fan i) := by
  letI := (fan.cone i).atlas.charts
  letI := (toricFanAtlas fan).charts
  let φ := toricChartPartialHomeomorph fan i
  let Φ : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (ToricFanSpace fan) (Fin n → ℂ) 1 := {
    toPartialEquiv := φ.toPartialEquiv
    open_source := φ.open_source
    open_target := φ.open_target
    contMDiffOn_toFun := (toricChartPartialHomeomorph_spec fan i).2.2.2.1
    contMDiffOn_invFun := (toricChartPartialHomeomorph_spec fan i).2.2.2.2 }
  have he : (fun p : (fan.cone i).characterPoint => Φ.symm (((fan.cone i).coordinateHomeomorph p).val)) =
      toricChartMap fan i := by
    funext p
    rw [← (toricChartPartialHomeomorph_topology fan i).2.2 p]
    apply φ.left_inv
    rw [(toricChartPartialHomeomorph_topology fan i).1]
    exact Set.mem_range_self p
  intro p
  have hp : ((fan.cone i).coordinateHomeomorph p).val ∈ Φ.symm.source := by
    change ((fan.cone i).coordinateHomeomorph p).val ∈ φ.target
    rw [(toricChartPartialHomeomorph_topology fan i).2.1]
    exact ((fan.cone i).coordinateHomeomorph p).property
  have hh := toric_localDiffeomorph_comp
    (f := fun p : (fan.cone i).characterPoint => ((fan.cone i).coordinateHomeomorph p).val)
    (g := Φ.symm) ((fan.cone i).coordinate_localDiffeomorph p) ⟨Φ.symm,hp,Set.eqOn_refl _ _⟩
  change IsLocalDiffeomorphAt _ _ _ (fun p => Φ.symm (((fan.cone i).coordinateHomeomorph p).val)) p at hh
  rw [he] at hh
  exact hh

theorem toricChartMap_open (i : ι) : IsOpenEmbedding (toricChartMap fan i) ∧
    Hol (fan.cone i).atlas.charts (toricFanAtlas fan).charts (toricChartMap fan i) :=
  by
    letI := (fan.cone i).atlas.charts
    letI := (toricFanAtlas fan).charts
    exact ⟨toricChartMap_isOpenEmbedding fan i,(toricChartMap_localDiffeomorph fan i).contMDiff⟩

theorem toricChartMap_covered (x : ToricFanSpace fan) : ∃ i p, toricChartMap fan i p=x :=
  toricChartMap_surjective fan x

theorem toricChartMap_overlap (i j k : ι) (hi : (fan.cone k).IsFace (fan.cone i))
    (hj : (fan.cone k).IsFace (fan.cone j)) (p : (fan.cone k).characterPoint) :
    toricChartMap fan i ((fan.cone k).faceEmbedding (fan.cone i) hi p) =
      toricChartMap fan j ((fan.cone k).faceEmbedding (fan.cone j) hj p) :=
  Quotient.sound ⟨k,hi,hj,p,rfl,rfl⟩

def IsSubfan (J : Set ι) : Prop := ∀ i ∈ J, ∀ j, (fan.cone j).IsFace (fan.cone i) → j ∈ J

def restrictFan (J : Set ι) (hJ : IsSubfan fan J) : SmoothFan n J where
  cone i := fan.cone i.val
  injective := by
    intro i j he
    exact Subtype.ext (fan.injective he)
  faces := by
    intro i τ hτ
    obtain ⟨j,hj⟩ := fan.faces i.val τ hτ
    have hjJ := hJ i.val i.property j ((SmoothCone.IsFace.congr_left hj).mpr hτ)
    exact ⟨⟨j,hjJ⟩,hj⟩
  intersections := by
    intro i j
    obtain ⟨k,hi,hj,hk⟩ := fan.intersections i.val j.val
    exact ⟨⟨k,hJ i.val i.property k hi⟩,hi,hj,hk⟩

theorem restrictFan_cone (J : Set ι) (hJ : IsSubfan fan J) (i : J) :
    (restrictFan fan J hJ).cone i=fan.cone i.val := rfl

def subfanEmbedding (J : Set ι) (hJ : IsSubfan fan J) :
    ToricFanSpace (restrictFan fan J hJ) → ToricFanSpace fan :=
  Quotient.lift (fun p => toricChartMap fan p.1.val p.2) (by
    rintro p q ⟨k,hi,hj,x,hx,hy⟩
    exact Quotient.sound ⟨k.val,hi,hj,x,hx,hy⟩)

theorem subfanEmbedding_chart (J : Set ι) (hJ : IsSubfan fan J)
    (i : J) (p : (fan.cone i.val).characterPoint) :
    subfanEmbedding fan J hJ
      (toricChartMap (restrictFan fan J hJ) i
        (cast
          (congrArg (fun σ : SmoothCone n => σ.characterPoint)
            (restrictFan_cone fan J hJ i).symm) p)) =
      toricChartMap fan i.val p := rfl

/-- Inclusion of a subfan does not identify new character points. -/
theorem subfanEmbedding_injective (J : Set ι) (hJ : IsSubfan fan J) :
    Function.Injective (subfanEmbedding fan J hJ) := by
  intro x y
  induction x using Quotient.inductionOn with | h p =>
    induction y using Quotient.inductionOn with | h q =>
      intro heq
      obtain ⟨k,hi,hj,z,hx,hy⟩ := Quotient.exact heq
      exact Quotient.sound ⟨⟨k,hJ p.1.val p.1.property k hi⟩,hi,hj,z,hx,hy⟩

/-- Subfan inclusion is continuous for the quotient topologies. -/
theorem subfanEmbedding_continuous (J : Set ι) (hJ : IsSubfan fan J) :
    Continuous (subfanEmbedding fan J hJ) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact toricChartMap_continuous fan i.val

/-- Images of open sets under subfan inclusion are unions of open chart images. -/
theorem subfanEmbedding_isOpenMap (J : Set ι) (hJ : IsSubfan fan J) :
    IsOpenMap (subfanEmbedding fan J hJ) := by
  intro S hS
  have he : subfanEmbedding fan J hJ '' S =
      ⋃ i : J, toricChartMap fan i.val '' (toricChartMap (restrictFan fan J hJ) i ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,p,rfl⟩ := toricChartMap_surjective (restrictFan fan J hJ) x
      exact Set.mem_iUnion.mpr ⟨i,p,hx,rfl⟩
    · intro hy
      obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨toricChartMap (restrictFan fan J hJ) i p,hp,rfl⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  exact toricChartMap_isOpenMap fan i.val _
    (hS.preimage (toricChartMap_continuous (restrictFan fan J hJ) i))

theorem subfanEmbedding_open (J : Set ι) (hJ : IsSubfan fan J) :
    IsOpenEmbedding (subfanEmbedding fan J hJ) ∧
    Hol (toricFanAtlas (restrictFan fan J hJ)).charts (toricFanAtlas fan).charts
      (subfanEmbedding fan J hJ) := by
  refine ⟨.of_continuous_injective_isOpenMap (subfanEmbedding_continuous fan J hJ)
    (subfanEmbedding_injective fan J hJ) (subfanEmbedding_isOpenMap fan J hJ),?_⟩
  letI := (toricFanAtlas (restrictFan fan J hJ)).charts
  letI := (toricFanAtlas fan).charts
  intro x
  obtain ⟨i,p,rfl⟩ := toricChartMap_surjective (restrictFan fan J hJ) x
  letI := ((restrictFan fan J hJ).cone i).atlas.charts
  apply ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
    (toricChartMap_localDiffeomorph (restrictFan fan J hJ) i p)
  exact (toricChartMap_open fan i.val).2 p

/-- In a positive ray expansion of a face point, coefficients outside the face vanish. -/
theorem SmoothCone.IsFace.coefficient_zero {σ τ : SmoothCone n} (h : τ.IsFace σ)
    (v : Fin n → ℝ) (hv : v ∈ τ.realCone) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hs : ∀ i, σ.dimension ≤ i.val → t i=0)
    (he : v=∑ i, t i • (fun j => (σ.basis i j:ℝ)))
    (i : Fin n) (hi : i.val < σ.dimension) (hout : (fun j => (σ.basis i j:ℝ)) ∉ τ.realCone) :
    t i=0 := by
  obtain ⟨l,hl,hcone⟩ := h
  have hlv : l v=0 := by rw [hcone] at hv; exact hv.2
  have hsum : ∑ j, t j * l (fun k => (σ.basis j k:ℝ))=0 := by
    simpa only [he,map_sum,map_smul,smul_eq_mul] using hlv
  have hn : ∀ j : Fin n, 0 ≤ t j * l (fun k => (σ.basis j k:ℝ)) := by
    intro j
    by_cases hj : j.val < σ.dimension
    · exact mul_nonneg (ht j) (hl _ (σ.ray_mem j hj))
    · rw [hs j (by omega),zero_mul]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum i (Finset.mem_univ i)
  apply (mul_eq_zero.mp hzero).resolve_right
  intro hz
  apply hout
  rw [hcone]
  exact ⟨σ.ray_mem i hi,hz⟩

/-- A face of a polyhedral cone is determined by its generating rays. -/
theorem SmoothCone.IsFace.eq_of_rays {σ τ κ : SmoothCone n}
    (hτ : τ.IsFace σ) (hκ : κ.IsFace σ)
    (hr : ∀ i : Fin n, i.val < σ.dimension →
      ((fun j => (σ.basis i j:ℝ)) ∈ τ.realCone ↔ (fun j => (σ.basis i j:ℝ)) ∈ κ.realCone)) :
    τ.realCone=κ.realCone := by
  suffices hsub : ∀ (τ κ : SmoothCone n), τ.IsFace σ → κ.IsFace σ →
      (∀ i : Fin n, i.val < σ.dimension →
        (fun j => (σ.basis i j:ℝ)) ∈ τ.realCone → (fun j => (σ.basis i j:ℝ)) ∈ κ.realCone) →
      τ.realCone ⊆ κ.realCone from
    Set.Subset.antisymm (hsub τ κ hτ hκ (fun i hi => (hr i hi).mp))
      (hsub κ τ hκ hτ (fun i hi => (hr i hi).mpr))
  intro τ κ hτ hκ hr v hv
  obtain ⟨t,ht,hs,he⟩ := hτ.subset hv
  obtain ⟨l,hl,hcone⟩ := hκ
  rw [hcone]
  refine ⟨⟨t,ht,hs,he⟩,?_⟩
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul,smul_eq_mul]
  by_cases hd : i.val < σ.dimension
  · by_cases hvτ : (fun j => (σ.basis i j:ℝ)) ∈ τ.realCone
    · have hvκ := hr i hd hvτ
      rw [hcone] at hvκ
      rw [hvκ.2,mul_zero]
    · rw [hτ.coefficient_zero v hv t ht hs he i hd hvτ,zero_mul]
  · rw [hs i (by omega),zero_mul]

/-- A cone in a fan has only finitely many faces in that fan. -/
theorem fan_faces_finite (i : ι) : {j : ι | (fan.cone j).IsFace (fan.cone i)}.Finite := by
  classical
  let f : {j : ι // (fan.cone j).IsFace (fan.cone i)} → Set (Fin n) :=
    fun j => {k | (fun r => ((fan.cone i).basis k r:ℝ)) ∈ (fan.cone j.val).realCone}
  have hf : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    apply fan.injective
    apply j.property.eq_of_rays k.property
    intro a ha
    exact Set.ext_iff.mp he a
  change Finite {j : ι // (fan.cone j).IsFace (fan.cone i)}
  exact Finite.of_injective f hf

theorem toricFan_finite_pair (x y : ToricFanSpace fan) :
    ∃ J : Set ι, J.Finite ∧ ∃ hJ : IsSubfan fan J,
      x ∈ Set.range (subfanEmbedding fan J hJ) ∧ y ∈ Set.range (subfanEmbedding fan J hJ) := by
  obtain ⟨i,p,rfl⟩ := toricChartMap_surjective fan x
  obtain ⟨j,q,rfl⟩ := toricChartMap_surjective fan y
  let J : Set ι := {k | (fan.cone k).IsFace (fan.cone i)} ∪ {k | (fan.cone k).IsFace (fan.cone j)}
  have hJ : IsSubfan fan J := by
    intro k hk l hl
    rcases hk with hk | hk
    · exact Or.inl (hl.trans hk)
    · exact Or.inr (hl.trans hk)
  refine ⟨J,(fan_faces_finite fan i).union (fan_faces_finite fan j),hJ,?_,?_⟩
  · let i' : J := ⟨i,Or.inl (SmoothCone.IsFace.refl _)⟩
    exact ⟨toricChartMap (restrictFan fan J hJ) i' p,rfl⟩
  · let j' : J := ⟨j,Or.inr (SmoothCone.IsFace.refl _)⟩
    exact ⟨toricChartMap (restrictFan fan J hJ) j' q,rfl⟩

namespace SmoothCone

/-- The real coordinate functional dual to an integral basis vector. -/
def realCoordinate (σ : SmoothCone n) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct (fun j => ((σ.characterCoordinate i).val j:ℝ)) v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

/-- The real dual coordinates take their Kronecker values on the integral rays. -/
theorem realCoordinate_ray (σ : SmoothCone n) (i k : Fin n) :
    σ.realCoordinate i (fun j => (σ.basis k j:ℝ))=if k=i then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (σ.dual_basis_pair i k)
  simpa only [realCoordinate,characterCoordinate,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,
    Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_one,Int.cast_zero] using h

/-- Expanding the real coordinates recovers the vector. -/
theorem realCoordinate_reconstruct (σ : SmoothCone n) (v : Fin n → ℝ) :
    ∑ i, σ.realCoordinate i v • (fun j => (σ.basis i j:ℝ))=v := by
  classical
  ext j
  have hb (k : Fin n) :
      ∑ i, (σ.basis.repr (Pi.single k 1) i:ℝ)*(σ.basis i j:ℝ) = if j=k then 1 else 0 := by
    have h := congrArg (fun z : Fin n → ℤ => (z j:ℝ)) (σ.basis.sum_repr (Pi.single k 1))
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
      Pi.single_apply,Int.cast_ite,Int.cast_one,Int.cast_zero] using h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i, (∑ k, (σ.basis.repr (Pi.single k 1) i:ℝ)*v k)*(σ.basis i j:ℝ))=v j
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, v k * ∑ i, (σ.basis.repr (Pi.single k 1) i:ℝ)*(σ.basis i j:ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = v j := by simp_rw [hb]; simp

/-- Projection to the coordinates complementary to the span of a cone. -/
def transverseProjection (σ : SmoothCone n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := if i.val < σ.dimension then 0 else σ.realCoordinate i v
  map_add' v w := by
    ext i
    change (if i.val < σ.dimension then 0 else σ.realCoordinate i (v+w)) =
      (if i.val < σ.dimension then 0 else σ.realCoordinate i v) +
        (if i.val < σ.dimension then 0 else σ.realCoordinate i w)
    split_ifs <;> simp_all
  map_smul' c v := by ext i; split_ifs <;> simp_all

/-- The transverse projection vanishes on the cone. -/
theorem transverseProjection_zero (σ : SmoothCone n) (v : Fin n → ℝ) (hv : v ∈ σ.realCone) :
    σ.transverseProjection v=0 := by
  classical
  obtain ⟨t,ht,hs,rfl⟩ := hv
  ext i
  change (if i.val < σ.dimension then 0 else σ.realCoordinate i (∑ k, t k • (fun j => (σ.basis k j:ℝ))))=0
  split_ifs with hi
  · rfl
  · simp only [map_sum,map_smul,smul_eq_mul,realCoordinate_ray]
    simp [hs i (by omega)]

/-- A vector killed by the transverse projection is a difference of two cone vectors. -/
theorem transverseProjection_kernel (σ : SmoothCone n) (v : Fin n → ℝ)
    (hv : σ.transverseProjection v=0) :
    ∃ a ∈ σ.realCone, ∃ b ∈ σ.realCone, v=a-b := by
  classical
  have hz (i : Fin n) (hi : σ.dimension ≤ i.val) : σ.realCoordinate i v=0 := by
    have h := congrFun hv i
    have hn : ¬i.val < σ.dimension := by omega
    simpa only [transverseProjection,LinearMap.coe_mk,AddHom.coe_mk,if_neg hn,Pi.zero_apply] using h
  let a : Fin n → ℝ := ∑ i, max (σ.realCoordinate i v) 0 • (fun j => (σ.basis i j:ℝ))
  let b : Fin n → ℝ := ∑ i, max (-(σ.realCoordinate i v)) 0 • (fun j => (σ.basis i j:ℝ))
  refine ⟨a,⟨_,fun i => le_max_right _ _,?_,rfl⟩,
    b,⟨_,fun i => le_max_right _ _,?_,rfl⟩,?_⟩
  · intro i hi
    rw [hz i hi]; simp
  · intro i hi
    rw [hz i hi]; simp
  · rw [← σ.realCoordinate_reconstruct v]
    dsimp [a,b]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← sub_smul]
    congr 1
    by_cases h : 0 ≤ σ.realCoordinate i v
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · have hn : σ.realCoordinate i v ≤ 0 := le_of_not_ge h
      rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_sub,neg_neg]

/-- The real cone is closed under addition. -/
theorem realCone_add (σ : SmoothCone n) {v w : Fin n → ℝ}
    (hv : v ∈ σ.realCone) (hw : w ∈ σ.realCone) : v+w ∈ σ.realCone := by
  obtain ⟨a,ha,ha0,rfl⟩ := hv
  obtain ⟨b,hb,hb0,rfl⟩ := hw
  refine ⟨a+b,fun i => add_nonneg (ha i) (hb i),?_,?_⟩
  · intro i hi
    change a i+b i=0
    rw [ha0 i hi,hb0 i hi]; ring
  · simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

/-- The zero vector belongs to the real cone. -/
theorem realCone_zero (σ : SmoothCone n) : (0:Fin n → ℝ) ∈ σ.realCone := by
  refine ⟨0,fun _ => le_rfl,fun _ _ => rfl,?_⟩
  simp

/-- Nonnegative scaling preserves the real cone. -/
theorem realCone_smul (σ : SmoothCone n) {v : Fin n → ℝ} (hv : v ∈ σ.realCone)
    {t : ℝ} (ht : 0 ≤ t) : t • v ∈ σ.realCone := by
  obtain ⟨a,ha,ha0,rfl⟩ := hv
  refine ⟨t • a,fun i => mul_nonneg ht (ha i),?_,?_⟩
  · intro i hi
    change t*a i=0
    rw [ha0 i hi,mul_zero]
  · simp only [Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]

/-- Finite sums of cone vectors stay in the cone. -/
theorem realCone_sum (σ : SmoothCone n) {α : Type*} (s : Finset α) (f : α → (Fin n → ℝ))
    (hf : ∀ i ∈ s, f i ∈ σ.realCone) : ∑ i ∈ s, f i ∈ σ.realCone := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.realCone_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact σ.realCone_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end SmoothCone

namespace SmoothCone

/-- The generating rays of a cone which are outside a given face. -/
abbrev ExteriorRay (σ κ : SmoothCone n) :=
  {i : Fin n // i.val < σ.dimension ∧ (fun j => (σ.basis i j:ℝ)) ∉ κ.realCone}

/-- The positive-cone component of a signed pair of exterior rays. -/
def separationLeft (σ τ κ : SmoothCone n) : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ → (Fin n → ℝ)
  | Sum.inl i => fun j => (σ.basis i.val j:ℝ)
  | Sum.inr _ => 0

/-- The negative-cone component of a signed pair of exterior rays. -/
def separationRight (σ τ κ : SmoothCone n) : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ → (Fin n → ℝ)
  | Sum.inl _ => 0
  | Sum.inr i => fun j => (τ.basis i.val j:ℝ)

/-- Signed exterior rays in the quotient by the common-face span. -/
def separationVector (σ τ κ : SmoothCone n) (i : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ) : Fin n → ℝ :=
  κ.transverseProjection (σ.separationLeft τ κ i-σ.separationRight τ κ i)

/-- Exterior rays of two cones meeting in a common face admit no positive relation modulo the face. -/
theorem separationVector_convexHull_excludes_zero (σ τ κ : SmoothCone n)
    (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ) (he : κ.realCone=σ.realCone ∩ τ.realCone) :
    (0:Fin n → ℝ) ∉ convexHull ℝ (Set.range (σ.separationVector τ κ)) := by
  classical
  intro hzero
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨s,t,ht,htsum,hcombo⟩ := hzero
  rw [Finset.affineCombination_eq_linear_combination _ _ _ htsum] at hcombo
  let v : Fin n → ℝ := ∑ i ∈ s, t i • σ.separationLeft τ κ i
  let w : Fin n → ℝ := ∑ i ∈ s, t i • σ.separationRight τ κ i
  have hleft (i : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ) : σ.separationLeft τ κ i ∈ σ.realCone := by
    cases i with
    | inl i => exact σ.ray_mem i.val i.property.1
    | inr i => exact σ.realCone_zero
  have hright (i : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ) : σ.separationRight τ κ i ∈ τ.realCone := by
    cases i with
    | inl i => exact τ.realCone_zero
    | inr i => exact τ.ray_mem i.val i.property.1
  have hv : v ∈ σ.realCone := σ.realCone_sum s _ (fun i hi => σ.realCone_smul (hleft i) (ht i hi))
  have hw : w ∈ τ.realCone := τ.realCone_sum s _ (fun i hi => τ.realCone_smul (hright i) (ht i hi))
  have hp : κ.transverseProjection (v-w)=0 := by
    have hh : κ.transverseProjection (v-w)=∑ i ∈ s, t i • σ.separationVector τ κ i := by
      simp only [v,w,separationVector,map_sub,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
    rw [hh]
    exact hcombo
  obtain ⟨a,ha,b,hb,hab⟩ := κ.transverseProjection_kernel (v-w) hp
  have hvb : v+b=w+a := by linear_combination hab
  have hvbκ : v+b ∈ κ.realCone := by
    rw [he]
    exact ⟨σ.realCone_add hv (hκσ.subset hb),hvb.symm ▸ τ.realCone_add hw (hκτ.subset ha)⟩
  have hwaκ : w+a ∈ κ.realCone := hvb ▸ hvbκ
  obtain ⟨l,hl,hel⟩ := hκσ
  obtain ⟨k,hk,hek⟩ := hκτ
  have hlv : l v=0 := by
    have hz : l (v+b)=0 := by rw [hel] at hvbκ; exact hvbκ.2
    have hb' : l b=0 := by rw [hel] at hb; exact hb.2
    simpa only [map_add,hb',add_zero] using hz
  have hkw : k w=0 := by
    have hz : k (w+a)=0 := by rw [hek] at hwaκ; exact hwaκ.2
    have ha' : k a=0 := by rw [hek] at ha; exact ha.2
    simpa only [map_add,ha',add_zero] using hz
  have htl : ∀ i ∈ s, t i * l (σ.separationLeft τ κ i)=0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (ht i hi) (hl _ (hleft i)))).mp
    simpa only [v,map_sum,map_smul,smul_eq_mul] using hlv
  have htr : ∀ i ∈ s, t i * k (σ.separationRight τ κ i)=0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (ht i hi) (hk _ (hright i)))).mp
    simpa only [w,map_sum,map_smul,smul_eq_mul] using hkw
  have htzero : ∀ i ∈ s, t i=0 := by
    intro i hi
    cases i with
    | inl i =>
      apply (mul_eq_zero.mp (htl (Sum.inl i) hi)).resolve_right
      intro hz
      apply i.property.2
      exact (Set.ext_iff.mp hel (fun j => (σ.basis i.val j:ℝ))).mpr
        ⟨σ.ray_mem i.val i.property.1,hz⟩
    | inr i =>
      apply (mul_eq_zero.mp (htr (Sum.inr i) hi)).resolve_right
      intro hz
      apply i.property.2
      exact (Set.ext_iff.mp hek (fun j => (τ.basis i.val j:ℝ))).mpr
        ⟨τ.ray_mem i.val i.property.1,hz⟩
  have hz := Finset.sum_eq_zero htzero
  linarith

/-- A real linear functional strictly separates the exterior rays modulo their common face. -/
theorem separationVector_positive (σ τ κ : SmoothCone n)
    (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ) (he : κ.realCone=σ.realCone ∩ τ.realCone) :
    ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, ∀ i : σ.ExteriorRay κ ⊕ τ.ExteriorRay κ,
      0 < f (σ.separationVector τ κ i) := by
  have hclosed := ((Set.finite_range (σ.separationVector τ κ)).isCompact_convexHull ℝ).isClosed
  obtain ⟨f,c,hc,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed
    (σ.separationVector_convexHull_excludes_zero τ κ hκσ hκτ he)
  refine ⟨f,fun i => ?_⟩
  have hc' : 0 < c := by simpa only [map_zero] using hc
  exact hc'.trans (hf _ (subset_convexHull ℝ _ (Set.mem_range_self i)))

end SmoothCone

/-- A finite family of rational numbers admits one positive common denominator. -/
theorem toric_rational_common_denominator (q : Fin n → ℚ) :
    ∃ d : ℝ, 0 < d ∧ ∃ a : Fin n → ℤ, ∀ i, (a i:ℝ)=d*(q i:ℝ) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose a ha using hb
  have hbne : (b.val:ℤ)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have hbR : (b.val:ℝ)≠0 := by exact_mod_cast hbne
  have haR (i : Fin n) : (a i:ℝ)=(b.val:ℝ)*(q i:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (ha i)
    simpa [Algebra.smul_def,algebraMap_int_eq] using h
  refine ⟨(b.val:ℝ)^2,sq_pos_of_ne_zero hbR,fun i => b.val*a i,?_⟩
  intro i
  rw [Int.cast_mul,haR]
  ring

/-- A strictly positive functional on finitely many vectors can be chosen with integral coordinates. -/
theorem toric_integer_positive {α : Type*} [Finite α] (v : α → (Fin n → ℝ))
    (f : (Fin n → ℝ) →L[ℝ] ℝ) (hf : ∀ i, 0 < f (v i)) :
    ∃ a : Fin n → ℤ, ∀ i, 0 < dotProduct (fun j => (a j:ℝ)) (v i) := by
  classical
  let c : Fin n → ℝ := fun j => f (Pi.single j 1)
  have hc (x : Fin n → ℝ) : dotProduct c x=f x := by
    calc
      _ = ∑ j, f (x j • Pi.single j 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [c,map_smul,smul_eq_mul,mul_comm]
      _ = f (∑ j, x j • Pi.single j 1) := by rw [map_sum]
      _ = f x := by congr 1; ext j; simp [Pi.single_apply,ite_apply]
  let U : Set (Fin n → ℝ) := {a | ∀ i : α, 0 < dotProduct a (v i)}
  have hU : IsOpen U := by
    have he : U=⋂ i : α, {a | 0 < dotProduct a (v i)} := by ext a; simp [U]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold dotProduct
    fun_prop
  have hne : U.Nonempty := ⟨c,fun i => by rw [hc]; exact hf i⟩
  have hd : DenseRange (fun q : Fin n → ℚ => fun j => (q j:ℝ)) :=
    DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hd.exists_mem_open hU hne
  obtain ⟨d,hd,a,ha⟩ := toric_rational_common_denominator q
  refine ⟨a,fun i => ?_⟩
  have heq : dotProduct (fun j => (a j:ℝ)) (v i)=d*dotProduct (fun j => (q j:ℝ)) (v i) := by
    simp only [dotProduct,ha,Finset.mul_sum,mul_assoc]
  rw [heq]
  exact mul_pos hd (hq i)

namespace SmoothCone

/-- An integral linear combination of the transverse dual coordinates. -/
def transverseCharacter (κ : SmoothCone n) (a : Fin n → ℤ) : Fin n → ℤ :=
  ∑ i, if i.val < κ.dimension then 0 else a i • (κ.characterCoordinate i).val

/-- The transverse character evaluates as the corresponding functional of the transverse projection. -/
theorem transverseCharacter_eval (κ : SmoothCone n) (a : Fin n → ℤ) (v : Fin n → ℝ) :
    dotProduct (fun j => (κ.transverseCharacter a j:ℝ)) v =
      dotProduct (fun j => (a j:ℝ)) (κ.transverseProjection v) := by
  classical
  have he : (fun j => (κ.transverseCharacter a j:ℝ)) =
      ∑ i, if i.val < κ.dimension then 0 else (a i:ℝ) •
        (fun j => ((κ.characterCoordinate i).val j:ℝ)) := by
    ext j
    simp only [transverseCharacter,Finset.sum_apply,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp_all
  rw [he,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hd : i.val < κ.dimension
  · simp [hd,transverseProjection]
  · simp [hd,transverseProjection,realCoordinate,smul_dotProduct]

/-- Cones meeting in a common face admit an integral separating character. -/
theorem integer_separation (σ τ κ : SmoothCone n)
    (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ) (he : κ.realCone=σ.realCone ∩ τ.realCone) :
    ∃ m : Fin n → ℤ,
      (∀ v ∈ κ.realCone, dotProduct (fun j => (m j:ℝ)) v=0) ∧
      (∀ i : Fin n, i.val < σ.dimension → (fun j => (σ.basis i j:ℝ)) ∉ κ.realCone →
        0 < dotProduct m (σ.basis i)) ∧
      (∀ i : Fin n, i.val < τ.dimension → (fun j => (τ.basis i j:ℝ)) ∉ κ.realCone →
        dotProduct m (τ.basis i) < 0) := by
  obtain ⟨f,hf⟩ := σ.separationVector_positive τ κ hκσ hκτ he
  obtain ⟨a,ha⟩ := toric_integer_positive (σ.separationVector τ κ) f hf
  refine ⟨κ.transverseCharacter a,?_,?_,?_⟩
  · intro v hv
    rw [κ.transverseCharacter_eval,κ.transverseProjection_zero v hv,dotProduct_zero]
  · intro i hi hn
    have h := ha (Sum.inl ⟨i,hi,hn⟩)
    have hp : 0 < dotProduct (fun j => (κ.transverseCharacter a j:ℝ)) (fun j => (σ.basis i j:ℝ)) := by
      rw [κ.transverseCharacter_eval]
      simpa only [separationVector,separationLeft,separationRight,sub_zero] using h
    have hp' : (0:ℝ) < ((dotProduct (κ.transverseCharacter a) (σ.basis i):ℤ):ℝ) := by
      simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using hp
    exact_mod_cast hp'
  · intro i hi hn
    have h := ha (Sum.inr ⟨i,hi,hn⟩)
    have hp : dotProduct (fun j => (κ.transverseCharacter a j:ℝ)) (fun j => (τ.basis i j:ℝ)) < 0 := by
      rw [κ.transverseCharacter_eval]
      simpa only [separationVector,separationLeft,separationRight,zero_sub,map_neg,dotProduct_neg,neg_pos] using h
    have hp' : ((dotProduct (κ.transverseCharacter a) (τ.basis i):ℤ):ℝ) < 0 := by
      simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using hp
    exact_mod_cast hp'

end SmoothCone

namespace SmoothCone

/-- The character monoid of the common face is the sum of the two cone character monoids. -/
theorem characterMonoid_sum (σ τ κ : SmoothCone n)
    (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ) (he : κ.realCone=σ.realCone ∩ τ.realCone)
    (z : κ.characterMonoid) :
    ∃ a : σ.characterMonoid, ∃ b : τ.characterMonoid, a.val+b.val=z.val := by
  classical
  obtain ⟨m,hm0,hmσ,hmτ⟩ := σ.integer_separation τ κ hκσ hκτ he
  have hzero {v : Fin n → ℤ} (hv : (fun j => (v j:ℝ)) ∈ κ.realCone) : dotProduct m v=0 := by
    have h := hm0 _ hv
    have h' : ((dotProduct m v:ℤ):ℝ)=0 := by
      simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using h
    exact_mod_cast h'
  have hσ (i : Fin n) (hi : i.val < σ.dimension) : 0 ≤ dotProduct m (σ.basis i) := by
    by_cases hv : (fun j => (σ.basis i j:ℝ)) ∈ κ.realCone
    · rw [hzero hv]
    · exact (hmσ i hi hv).le
  have hτ (i : Fin n) (hi : i.val < τ.dimension) : dotProduct m (τ.basis i) ≤ 0 := by
    by_cases hv : (fun j => (τ.basis i j:ℝ)) ∈ κ.realCone
    · rw [hzero hv]
    · exact (hmτ i hi hv).le
  let k : ℕ := ∑ i, (dotProduct z.val (σ.basis i)).natAbs
  have hk (i : Fin n) : -(dotProduct z.val (σ.basis i)) ≤ (k:ℤ) := by
    have hh : (dotProduct z.val (σ.basis i)).natAbs ≤ k :=
      Finset.single_le_sum (f := fun j => (dotProduct z.val (σ.basis j)).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hh' : ((dotProduct z.val (σ.basis i)).natAbs:ℤ) ≤ (k:ℤ) := by exact_mod_cast hh
    have habs : -(dotProduct z.val (σ.basis i)) ≤ ((dotProduct z.val (σ.basis i)).natAbs:ℤ) := by
      simpa only [Int.natCast_natAbs] using neg_le_abs (dotProduct z.val (σ.basis i))
    exact habs.trans hh'
  have ha : z.val+k • m ∈ σ.characterMonoid := by
    intro i hi
    rw [add_dotProduct,smul_dotProduct,nsmul_eq_mul]
    by_cases hv : (fun j => (σ.basis i j:ℝ)) ∈ κ.realCone
    · have hp := κ.character_nonneg z _ hv
      have hz' : 0 ≤ dotProduct z.val (σ.basis i) := by
        have hh : (0:ℝ) ≤ ((dotProduct z.val (σ.basis i):ℤ):ℝ) := by
          simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using hp
        exact_mod_cast hh
      rw [hzero hv,mul_zero,add_zero]
      exact hz'
    · have hm := hmσ i hi hv
      have hk0 : (0:ℤ) ≤ (k:ℤ) := by positivity
      have hh := hk i
      nlinarith
  have hb : -(k • m) ∈ τ.characterMonoid := by
    intro i hi
    rw [neg_dotProduct,smul_dotProduct,nsmul_eq_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hτ i hi))
  refine ⟨⟨_,ha⟩,⟨_,hb⟩,?_⟩
  simp

/-- The joint restriction from a common-face chart has closed image in the two affine charts. -/
theorem faceDiagonal_isClosed (σ τ κ : SmoothCone n)
    (hκσ : κ.IsFace σ) (hκτ : κ.IsFace τ) (he : κ.realCone=σ.realCone ∩ τ.realCone) :
    IsClosed (Set.range (fun p : κ.characterPoint =>
      (κ.faceEmbedding σ hκσ p,κ.faceEmbedding τ hκτ p))) := by
  classical
  choose a b hab using σ.characterMonoid_sum τ κ hκσ hκτ he
  let f : σ.characterPoint × τ.characterPoint → (Multiplicative κ.characterMonoid → ℂ) := fun p m =>
    p.1 (Multiplicative.ofAdd (a m.toAdd))*p.2 (Multiplicative.ofAdd (b m.toAdd))
  have hf (m : Multiplicative κ.characterMonoid) : Continuous (fun p => f p m) := by
    have hσ : Continuous (fun p : σ.characterPoint => p (Multiplicative.ofAdd (a m.toAdd))) :=
      (continuous_apply _).comp continuous_induced_dom
    have hτ : Continuous (fun p : τ.characterPoint => p (Multiplicative.ofAdd (b m.toAdd))) :=
      (continuous_apply _).comp continuous_induced_dom
    exact (hσ.comp continuous_fst).mul (hτ.comp continuous_snd)
  let d : κ.characterPoint → σ.characterPoint × τ.characterPoint :=
    fun p => (κ.faceEmbedding σ hκσ p,κ.faceEmbedding τ hκτ p)
  have hfd (p : κ.characterPoint) (m : Multiplicative κ.characterMonoid) : f (d p) m=p m := by
    change p (κ.faceMonoidMap σ hκσ (Multiplicative.ofAdd (a m.toAdd))) *
      p (κ.faceMonoidMap τ hκτ (Multiplicative.ofAdd (b m.toAdd))) = p m
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    exact hab m.toAdd
  let S : Set (σ.characterPoint × τ.characterPoint) := {p |
    f p 1=1 ∧
    (∀ m m', f p (m*m')=f p m*f p m') ∧
    (∀ m : Multiplicative σ.characterMonoid, f p (κ.faceMonoidMap σ hκσ m)=p.1 m) ∧
    (∀ m : Multiplicative τ.characterMonoid, f p (κ.faceMonoidMap τ hκτ m)=p.2 m)}
  have hS : IsClosed S := by
    apply IsClosed.inter (isClosed_eq (hf 1) continuous_const)
    apply IsClosed.inter
    · change IsClosed {p : σ.characterPoint × τ.characterPoint | ∀ m m', f p (m*m')=f p m*f p m'}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro m
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro m'
      exact isClosed_eq (hf (m*m')) ((hf m).mul (hf m'))
    · apply IsClosed.inter
      · change IsClosed {p : σ.characterPoint × τ.characterPoint |
          ∀ m : Multiplicative σ.characterMonoid, f p (κ.faceMonoidMap σ hκσ m)=p.1 m}
        rw [Set.ofPred_forall]
        apply isClosed_iInter
        intro m
        exact isClosed_eq (hf _) (((continuous_apply m).comp continuous_induced_dom).comp continuous_fst)
      · change IsClosed {p : σ.characterPoint × τ.characterPoint |
          ∀ m : Multiplicative τ.characterMonoid, f p (κ.faceMonoidMap τ hκτ m)=p.2 m}
        rw [Set.ofPred_forall]
        apply isClosed_iInter
        intro m
        exact isClosed_eq (hf _) (((continuous_apply m).comp continuous_induced_dom).comp continuous_snd)
  have hds : Set.range d=S := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      refine ⟨?_,?_,?_,?_⟩
      · rw [hfd]; exact q.map_one
      · intro m m'
        rw [hfd,hfd,hfd]
        exact q.map_mul m m'
      · intro m
        rw [hfd]
        rfl
      · intro m
        rw [hfd]
        rfl
    · rintro ⟨h1,hmul,hσ,hτ⟩
      let q : κ.characterPoint := { toFun := f p, map_one' := h1, map_mul' := hmul }
      refine ⟨q,?_⟩
      apply Prod.ext
      · apply MonoidHom.ext
        intro m
        exact hσ m
      · apply MonoidHom.ext
        intro m
        exact hτ m
  change IsClosed (Set.range d)
  rw [hds]
  exact hS

end SmoothCone

theorem finiteFan_hausdorff [Finite ι] : T2Space (ToricFanSpace fan) := by
  let q : ((i : ι) × (j : ι) × ((fan.cone i).characterPoint × (fan.cone j).characterPoint)) →
      ToricFanSpace fan × ToricFanSpace fan :=
    fun p => (toricChartMap fan p.1 p.2.2.1,toricChartMap fan p.2.1 p.2.2.2)
  have hc : Continuous q := continuous_sigma (fun i => continuous_sigma (fun j =>
    ((toricChartMap_continuous fan i).comp continuous_fst).prodMk
      ((toricChartMap_continuous fan j).comp continuous_snd)))
  have ho : IsOpenMap q := isOpenMap_sigma.mpr (fun i => isOpenMap_sigma.mpr (fun j =>
    (toricChartMap_isOpenMap fan i).prodMap (toricChartMap_isOpenMap fan j)))
  have hs : Function.Surjective q := by
    intro p
    obtain ⟨i,x,hx⟩ := toricChartMap_surjective fan p.1
    obtain ⟨j,y,hy⟩ := toricChartMap_surjective fan p.2
    exact ⟨⟨i,j,x,y⟩,Prod.ext hx hy⟩
  apply t2_iff_isClosed_diagonal.mpr
  apply (ho.isQuotientMap hc hs).isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro i
  apply isClosed_sigma_iff.mpr
  intro j
  obtain ⟨k,hi,hj,hk⟩ := fan.intersections i j
  have he : (fun p : (fan.cone i).characterPoint × (fan.cone j).characterPoint =>
      q ⟨i,j,p⟩) ⁻¹' Set.diagonal (ToricFanSpace fan) =
      Set.range (fun x : (fan.cone k).characterPoint =>
        ((fan.cone k).faceEmbedding (fan.cone i) hi x,(fan.cone k).faceEmbedding (fan.cone j) hj x)) := by
    ext p
    change (toricChartMap fan i p.1=toricChartMap fan j p.2) ↔ _
    rw [toricChartMap_eq_iff fan i j k hi hj hk]
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ⟨x,Prod.ext hx hy⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  change IsClosed ((fun p : (fan.cone i).characterPoint × (fan.cone j).characterPoint =>
    q ⟨i,j,p⟩) ⁻¹' Set.diagonal (ToricFanSpace fan))
  rw [he]
  exact (fan.cone i).faceDiagonal_isClosed (fan.cone j) (fan.cone k) hi hj hk

theorem toricFan_hausdorff_secondCountable [Countable ι] :
    T2Space (ToricFanSpace fan) ∧ SecondCountableTopology (ToricFanSpace fan) := by
  refine ⟨⟨?_⟩,ComplexManifold.coverAtlas_secondCountable (toricChartPartialHomeomorph fan)
    (toricChartPartialHomeomorph_covered fan)⟩
  intro x y hxy
  obtain ⟨J,hfin,hJ,hx,hy⟩ := toricFan_finite_pair fan x y
  letI : Finite J := hfin
  letI := finiteFan_hausdorff (restrictFan fan J hJ)
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hab : a≠b := fun h => hxy (congrArg (subfanEmbedding fan J hJ) h)
  obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ := t2_separation hab
  have he := (subfanEmbedding_open fan J hJ).1
  refine ⟨subfanEmbedding fan J hJ '' U,subfanEmbedding fan J hJ '' V,
    he.isOpenMap _ hU,he.isOpenMap _ hV,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩
  have hab := he.injective (haz.trans hbz.symm)
  subst b
  exact Set.disjoint_left.mp hUV ha hb

end ComplexGeometry
end
