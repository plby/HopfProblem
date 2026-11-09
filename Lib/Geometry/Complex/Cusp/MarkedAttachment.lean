/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.MarkedCap
import Lib.Geometry.Complex.Cusp.MarkedGerm
import Lib.Geometry.Complex.Cusp.MarkedInput
import Lib.Geometry.Complex.Cusp.MarkedOpen
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Lib.Geometry.Complex.Surface.BranchedCover

/-!
# The logarithmic identification of the end of the open piece

Let `R` be a filling radius of an analytic input. The end of the open piece
(`RealizationFunctor.AnalyticAssembly.endOpen`) is the preimage of the punctured disc of radius
`R` of the cusp chart. Its points are the classes `[cusp ζ, v]` of logarithmic points of large
height (`endMk`, `endMk_surjective`); two such classes agree exactly when the logarithmic points
differ by a power `n` of the peripheral element, which acts on the fibre by
`(z, y) ↦ (z, y + n B z)` followed by the untwisting translation `k(n)` and a lattice vector.

Subtracting the positive cusp polynomial and applying the corrected period matrix,
`[cusp ζ, v] ↦ [ζ, M(ζ)(v - k(ζ))]` is a well-defined biholomorphism of the end onto the
logarithmic quotient of the restricted periods (`logarithmicIdentification`): the peripheral
monodromy is absorbed by the polynomial, and the lattice becomes the period lattice
`ℤ² + G(ζ) ℤ²`. Composed with the punctured uniformization it attaches the end to the punctured
filled cap (`attachment`), by the exponential formula `attachment_exponential`.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff TensorProduct Matrix

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Monodromy

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

private theorem cast_mulVec' (B : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    (fun i => ((B.mulVec z) i : ℝ)) = (B.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (z i : ℝ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

private theorem coordinates_monodromy' (D : CuspDatum K ι) (k : K) :
    D.coordinates ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k) =
      ((D.coordinates k).1, (D.coordinates k).2 + D.block.mulVec (D.coordinates k).1) := by
  have h := D.monodromy_block (D.coordinates k).1 (D.coordinates k).2
  rwa [Prod.mk.eta, AddEquiv.symm_apply_apply] at h

private theorem realCoordinates_tmul' (D : CuspDatum K ι) (r : ℝ) (k : K) :
    realCoordinates D (r ⊗ₜ[ℤ] k) = r • realCoordinates D (latticeInclusion k) := by
  rw [← map_smul, latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The cusp coordinates of the peripheral monodromy: `(z, y) ↦ (z, y + B z)`. -/
private theorem coords_monodromy (D : CuspDatum K ι) (x : RealSpace K) :
    realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x) =
      ((realCoordinates D x).1,
        (realCoordinates D x).2 + (D.block.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates D x).1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul r k =>
    rw [realEquiv_apply_tmul, realCoordinates_tmul', realCoordinates_tmul']
    have h1 := realCoordinates_lattice D ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k)
    rw [coordinates_monodromy'] at h1
    change r • realCoordinates D (latticeInclusion ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k)) = _
    rw [h1, realCoordinates_lattice]
    refine Prod.ext rfl ?_
    funext i
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Pi.add_apply, Int.cast_add, smul_eq_mul,
      Matrix.mulVec_smul]
    rw [← cast_mulVec']
    ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.fst_add, Matrix.mulVec_add]
    abel

private theorem realAction_peripheral (D : CuspDatum K ι) :
    realAction D.affine ((cyclicGenerator D.affine.order 0 * cyclicGenerator D.affine.order 1)⁻¹) =
      realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv := by
  rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]

/-- The cusp coordinates of the powers of the peripheral element: `(z, y) ↦ (z, y + n B z)`. -/
private theorem coords_peripheral_zpow (D : CuspDatum K ι) (n : ℤ) (x : RealSpace K) :
    realCoordinates D (realAction D.affine
        (((cyclicGenerator D.affine.order 0 * cyclicGenerator D.affine.order 1)⁻¹) ^ n) x) =
      ((realCoordinates D x).1, (realCoordinates D x).2 +
        (n : ℝ) • (D.block.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates D x).1) := by
  set p := (cyclicGenerator D.affine.order 0 * cyclicGenerator D.affine.order 1)⁻¹
  have hp : ∀ x, realCoordinates D (realAction D.affine p x) =
      ((realCoordinates D x).1, (realCoordinates D x).2 +
        (D.block.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates D x).1) := by
    intro x
    rw [realAction_peripheral]
    exact coords_monodromy D x
  have hpi : ∀ x, realCoordinates D (realAction D.affine p⁻¹ x) =
      ((realCoordinates D x).1, (realCoordinates D x).2 -
        (D.block.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates D x).1) := by
    intro x
    have h := hp (realAction D.affine p⁻¹ x)
    rw [← realAction_mul_apply, mul_inv_cancel, realAction_one_apply] at h
    have h1 : (realCoordinates D (realAction D.affine p⁻¹ x)).1 = (realCoordinates D x).1 :=
      (congrArg Prod.fst h).symm
    refine Prod.ext h1 ?_
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [h2, h1]
    abel
  induction n using Int.induction_on generalizing x with
  | zero => simp [realAction_one_apply]
  | succ n ih =>
    rw [zpow_add_one, realAction_mul_apply, ih, hp]
    refine Prod.ext rfl ?_
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_smul, one_smul]
    abel
  | pred n ih =>
    rw [zpow_sub_one, realAction_mul_apply, ih, hpi]
    refine Prod.ext rfl ?_
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, sub_smul, one_smul]
    abel

private theorem nilpotent_square' (D : CuspDatum K ι) (v : RealSpace K) :
    realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
        (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv v - v) =
      realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv v - v := by
  apply (realCoordinates D).injective
  simp only [map_sub, coords_monodromy]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_sub, Prod.fst_sub, sub_self, Matrix.mulVec_zero, add_zero]
    abel

private theorem positivePolynomial_shift' (D : CuspDatum K ι) (s : ℝ) :
    positivePolynomial D.affine (s+1) =
      realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
        (positivePolynomial D.affine s) + peripheralShift D.affine := by
  set M := realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
  have hw : M (M (peripheralShift D.affine) - peripheralShift D.affine) =
      M (peripheralShift D.affine) - peripheralShift D.affine :=
    nilpotent_square' D (peripheralShift D.affine)
  simp only [positivePolynomial]
  rw [map_add, map_smul, map_smul, hw]
  module

private theorem peripheral_mk' (A : FiniteAffineData K) (x : RealSpace K) :
    affineTorusAction A ((cyclicGenerator A.order 0 * cyclicGenerator A.order 1)⁻¹) (torusMk x) =
      torusMk (realEquiv ((A.linear 0 * A.linear 1)⁻¹).toAddEquiv x + peripheralShift A) := by
  rw [MarkedLatticeExtension.affineTorusAction_apply, torusLinearAction_mk, map_add]
  have hP := ((finiteLift A 0 * finiteLift A 1)⁻¹).compatible
  rw [peripheral_shift] at hP
  have hb : ((finiteLift A 0 * finiteLift A 1)⁻¹).base =
      (cyclicGenerator A.order 0 * cyclicGenerator A.order 1)⁻¹ := rfl
  rw [hb] at hP
  have hra : realAction A ((cyclicGenerator A.order 0 * cyclicGenerator A.order 1)⁻¹) =
      realEquiv ((A.linear 0 * A.linear 1)⁻¹).toAddEquiv := by
    rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]
  rw [← hP, hra]
  rfl

/-- The translation part of the powers of the peripheral element is the class of the positive
polynomial at the integers. -/
private theorem cocycle_peripheral_zpow (D : CuspDatum K ι) (n : ℤ) :
    affineCocycle D.affine
        (((cyclicGenerator D.affine.order 0 * cyclicGenerator D.affine.order 1)⁻¹) ^ n) =
      torusMk (positivePolynomial D.affine (n : ℝ)) := by
  set p := (cyclicGenerator D.affine.order 0 * cyclicGenerator D.affine.order 1)⁻¹
  have hstep : ∀ s : ℝ, affineTorusAction D.affine p (torusMk (positivePolynomial D.affine s)) =
      torusMk (positivePolynomial D.affine (s+1)) := by
    intro s
    rw [peripheral_mk', positivePolynomial_shift']
  unfold affineCocycle
  induction n using Int.induction_on with
  | zero => simp [positivePolynomial]
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, ih, hstep]
    push_cast
    ring_nf
  | pred n ih =>
    have h : affineTorusAction D.affine p (affineTorusAction D.affine (p ^ (-(n:ℤ) - 1)) 0) =
        affineTorusAction D.affine p (torusMk (positivePolynomial D.affine ((-(n:ℤ) - 1 : ℤ) : ℝ))) := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← zpow_one_add, hstep]
      rw [show (1 : ℤ) + (-(n:ℤ) - 1) = -(n:ℤ) by ring, ih]
      push_cast
      ring_nf
    exact (affineTorusAction D.affine p).injective h

end Monodromy

section Untwisting

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The action `(z, y) ↦ (z, y + n B z)` of the `n`-th peripheral power in cusp coordinates. -/
private def shearFibre (D : CuspDatum K ι) (n : ℤ) (v : RealFibre) : RealFibre :=
  (v.1, v.2 + (n : ℝ) • (D.block.map (Int.cast : ℤ → ℝ)).mulVec v.1)

/-- The cusp coordinates of the positive polynomial. -/
private theorem coords_positivePolynomial' (D : CuspDatum K ι) (s : ℝ) :
    realCoordinates D (positivePolynomial D.affine s) =
      (s • (realCoordinates D (peripheralShift D.affine)).1,
        s • (realCoordinates D (peripheralShift D.affine)).2 + (s*(s-1)/2) •
          (D.block.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates D (peripheralShift D.affine)).1) := by
  rw [positivePolynomial, map_add, map_smul, map_smul, map_sub, coords_monodromy]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, add_sub_cancel_left]

private theorem cast_mulVec_real (B : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℝ) :
    (fun i => (((B.map (Int.cast : ℤ → ℝ)).mulVec x) i : ℂ)) =
      (B.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (x i : ℂ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- The untwisting identity: the peripheral power `n` with the translation `k(n)` and a fibre
vector `ℓ` changes the corrected period of `v - k(ζ)` by `ℓ₂ + G(ζ + n) ℓ₁`. -/
private theorem untwist {S : Type u} [TopologicalSpace S] {B : Type u} [TopologicalSpace B]
    {D : CuspDatum K ι} {base : Base D.affine.order S B} (P : Input D base)
    (ζ : ℂ) (n : ℤ) (v ℓ : RealFibre) :
    P.extension.matrix (ζ + n) ((normalizedRealForm 2).embed
        (shearFibre D n v + realCoordinates D (positivePolynomial D.affine n) + ℓ) -
          polynomial D (ζ + n)) =
      P.extension.matrix ζ ((normalizedRealForm 2).embed v - polynomial D ζ) +
        (fun i => (ℓ.2 i : ℂ)) +
        (-(ζ + n) • D.block.map (Int.cast : ℤ → ℂ) +
          P.correction.value (Complex.exp (2*Real.pi*Complex.I*(ζ + n)))).mulVec
          (fun i => (ℓ.1 i : ℂ)) := by
  have hexp : Complex.exp (2*Real.pi*Complex.I*(ζ + n)) = Complex.exp (2*Real.pi*Complex.I*ζ) :=
    cuspExp_add_int ζ n
  rw [P.extension.formula, P.extension.formula, hexp]
  simp only [ContinuousLinearEquiv.refl_apply]
  have hemb : ∀ u : RealFibre, (normalizedRealForm 2).embed u =
      ((fun i => (u.1 i : ℂ)), fun i => (u.2 i : ℂ)) := fun u => rfl
  set c := realCoordinates D (peripheralShift D.affine)
  have hN : realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
      (peripheralShift D.affine) - peripheralShift D.affine) =
        (0, (D.block.map (Int.cast : ℤ → ℝ)).mulVec c.1) := by
    rw [map_sub, coords_monodromy]
    refine Prod.ext ?_ ?_
    · simp [c]
    · simp only [Prod.snd_sub, c]
      abel
  have hpoly : ∀ ξ : ℂ, polynomial D ξ = (ξ • (fun i => (c.1 i : ℂ)),
      ξ • (fun i => (c.2 i : ℂ)) + (ξ*(ξ-1)/2) •
        (D.block.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (c.1 i : ℂ))) := by
    intro ξ
    unfold polynomial
    simp only [hN, hemb]
    rw [← cast_mulVec_real]
    refine Prod.ext ?_ ?_
    · funext i
      simp [c]
    · rfl
  rw [hpoly, hpoly, coords_positivePolynomial']
  simp only [hemb, shearFibre]
  funext i
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Matrix.neg_apply]
  push_cast
  ring

end Untwisting

section EndBasics

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B}

private theorem openProjection_continuous' (P : Input D base) : Continuous (openProjection P) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  letI := base.coverAtlas.charts
  letI := base.compactAtlas.charts
  exact continuous_quot_lift _ ((base.projection_holomorphic.continuous).comp continuous_fst)

private theorem openMk_base' (P : Input D base) (g : CyclicFreeProduct D.affine.order) (z : S)
    (x : RealFibre) : ∃ x', openMk P z x = openMk P (base.action g z) x' := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D.affine g)
  refine ⟨realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c), ?_⟩
  have : (base.action g z, torusMk ((realCoordinates D).symm
      (realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c)))) =
      g • (z, torusMk ((realCoordinates D).symm x)) := by
    refine Prod.ext rfl ?_
    change _ = affineTorusAction D.affine g (torusMk ((realCoordinates D).symm x))
    rw [LinearEquiv.symm_apply_apply, MarkedLatticeExtension.affineTorusAction_apply,
      torusLinearAction_mk, map_add, hc]
  change _ = DiagonalQuotient.quotient _ _ _ (base.action g z, torusMk ((realCoordinates D).symm
    (realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c))))
  rw [this, DiagonalQuotient.quotient_smul]
  rfl

private theorem openMk_surjective' (P : Input D base) :
    Function.Surjective (fun p : S × RealFibre => openMk P p.1 p.2) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  intro y
  obtain ⟨⟨z, t⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ y
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  refine ⟨(z, realCoordinates D x), ?_⟩
  change DiagonalQuotient.quotient _ _ _ (z, torusMk ((realCoordinates D).symm
    (realCoordinates D x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The radius of a filling is below the radius of the cusp chart. -/
private theorem radius_lt_disc {P : Input D base} (R : Radius P) :
    R.value < Real.exp (-2*Real.pi*base.height) := by
  have h1 := lt_of_le_of_lt P.cusp_smaller R.cusp_small
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [← Real.exp_log R.positive]
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Points of the logarithmic strip of a filling radius lie in the strip of the cusp. -/
private def toBaseStrip {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) :
    LogStrip base.height :=
  ⟨ζ.val, lt_of_le_of_lt P.cusp_smaller (lt_trans R.cusp_small ζ.property)⟩

private theorem exp_mem_annulus {P : Input D base} (R : Radius P)
    (ζ : LogStrip (cuspHeight (periods R))) :
    0 < ‖Complex.exp (2*Real.pi*Complex.I*ζ.val)‖ ∧ ‖Complex.exp (2*Real.pi*Complex.I*ζ.val)‖ < R.value := by
  refine ⟨norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
  rw [cuspExp_norm, ← Real.exp_log R.positive]
  apply Real.exp_lt_exp.mpr
  have hs : -Real.log R.value/(2*Real.pi) < ζ.val.im := ζ.property
  have hpi := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at hs
  nlinarith

end EndBasics

section CuspChart

variable {m : Fin 2 → ℕ} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]

/-- A point of the logarithmic strip above a level: the given point when it lies above, and a
fixed point otherwise. -/
private def stripPoint (Y : ℝ) (w : ℂ) : LogStrip Y :=
  if h : Y < w.im then ⟨w, h⟩ else ⟨((|Y| + 1 : ℝ) : ℂ) * Complex.I, by
    change Y < (((|Y| + 1 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith [le_abs_self Y]⟩

private theorem stripPoint_of_lt {Y : ℝ} {w : ℂ} (h : Y < w.im) : stripPoint Y w = ⟨w, h⟩ :=
  dif_pos h

private instance stripNonempty (Y : ℝ) : Nonempty (LogStrip Y) := ⟨stripPoint Y 0⟩

/-- The inverse of the cusp above a level `Y`, as a chart of the cover. -/
private def cuspChart (base : Base m S B) (Y : ℝ) (hY : base.height ≤ Y) :
    OpenPartialHomeomorph S ℂ where
  toFun z := ((base.cusp_open.toOpenPartialHomeomorph base.cusp).symm z).val
  invFun w := base.cusp (stripPoint base.height w)
  source := base.cusp '' {ζ | Y < ζ.val.im}
  target := {w | Y < w.im}
  map_source' := by
    rintro _ ⟨ζ, hζ, rfl⟩
    change Y < (((base.cusp_open.toOpenPartialHomeomorph base.cusp).symm (base.cusp ζ)).val).im
    rw [base.cusp_open.toOpenPartialHomeomorph_left_inv]
    exact hζ
  map_target' := by
    intro w hw
    refine ⟨stripPoint base.height w, ?_, rfl⟩
    rw [stripPoint_of_lt (lt_of_le_of_lt hY hw)]
    exact hw
  left_inv' := by
    rintro _ ⟨ζ, -, rfl⟩
    change base.cusp (stripPoint base.height
      ((base.cusp_open.toOpenPartialHomeomorph base.cusp).symm (base.cusp ζ)).val) = base.cusp ζ
    rw [base.cusp_open.toOpenPartialHomeomorph_left_inv,
      stripPoint_of_lt ζ.property]
  right_inv' := by
    intro w hw
    change ((base.cusp_open.toOpenPartialHomeomorph base.cusp).symm
      (base.cusp (stripPoint base.height w))).val = w
    rw [base.cusp_open.toOpenPartialHomeomorph_left_inv,
      stripPoint_of_lt (lt_of_le_of_lt hY hw)]
  open_source := base.cusp_open.isOpenMap _
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := by
    refine continuous_subtype_val.comp_continuousOn
      ((base.cusp_open.toOpenPartialHomeomorph base.cusp).continuousOn_symm.mono ?_)
    rintro _ ⟨ζ, -, rfl⟩
    simp
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun w : ({w : ℂ | Y < w.im} : Set ℂ) =>
        (⟨w.val, lt_of_le_of_lt hY (show Y < w.val.im from w.property)⟩ : LogStrip base.height)) :=
      continuous_induced_rng.2 continuous_subtype_val
    refine (base.cusp_open.continuous.comp hc).congr fun w => ?_
    change base.cusp ⟨w.val, _⟩ = base.cusp (stripPoint base.height w.val)
    rw [stripPoint_of_lt (lt_of_le_of_lt hY (show Y < w.val.im from w.property))]

private theorem cuspChart_apply (base : Base m S B) (Y : ℝ) (hY : base.height ≤ Y)
    (ζ : LogStrip base.height) : cuspChart base Y hY (base.cusp ζ) = ζ.val := by
  change ((base.cusp_open.toOpenPartialHomeomorph base.cusp).symm (base.cusp ζ)).val = ζ.val
  rw [base.cusp_open.toOpenPartialHomeomorph_left_inv]

private theorem cuspChart_symm_apply (base : Base m S B) (Y : ℝ) (hY : base.height ≤ Y) (w : ℂ)
    (hw : base.height < w.im) : (cuspChart base Y hY).symm w = base.cusp ⟨w, hw⟩ := by
  change base.cusp (stripPoint base.height w) = _
  rw [stripPoint_of_lt hw]

/-- The atlas of a logarithmic strip as an open subset of the plane. -/
private def stripAtlas (Y : ℝ) : Atlas ℂ (LogStrip Y) := ⟨inferInstance, inferInstance⟩

private theorem cuspChart_holOn (base : Base m S B) (Y : ℝ) (hY : base.height ≤ Y) :
    HolOn base.coverAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) (cuspChart base Y hY)
      (cuspChart base Y hY).source ∧
    HolOn (inferInstance : ChartedSpace ℂ ℂ) base.coverAtlas.charts (cuspChart base Y hY).symm
      (cuspChart base Y hY).target := by
  letI := base.coverAtlas.charts
  haveI := base.coverAtlas.manifold
  set c := base.cusp_open.toOpenPartialHomeomorph base.cusp
  have hc : HolOn (stripAtlas base.height).charts base.coverAtlas.charts c c.source :=
    base.cusp_holomorphic.contMDiffOn
  have hcs := ComplexGeometry.liftGerm_curve_inverse (stripAtlas base.height) base.coverAtlas c hc
  constructor
  · have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z => (c.symm z).val) c.target :=
      contMDiff_subtype_val.comp_contMDiffOn hcs
    refine h1.mono ?_
    rintro _ ⟨ζ, -, rfl⟩
    simp [c]
  · let U : TopologicalSpace.Opens ℂ := ⟨{w | Y < w.im}, isOpen_lt continuous_const Complex.continuous_im⟩
    change ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun w => base.cusp (stripPoint base.height w)) U
    rw [ComplexManifold.holomorphic_on_open_iff U]
    have hle : U ≤ logStripOpen base.height := fun w hw => lt_of_le_of_lt hY hw
    have heq : (fun w : U => base.cusp (stripPoint base.height w)) =
        base.cusp ∘ TopologicalSpace.Opens.inclusion hle := by
      funext w
      simp only [Function.comp_apply]
      rw [stripPoint_of_lt (lt_of_le_of_lt hY w.property)]
    rw [heq]
    exact base.cusp_holomorphic.comp (contMDiff_inclusion hle)

end CuspChart

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def endOpen {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : TopologicalSpace.Opens (Open P) :=
  ⟨openProjection P ⁻¹' (base.disc '' {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R.value}), by
    refine IsOpen.preimage (openProjection_continuous' P) ?_
    have hsub : {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R.value} ⊆
        Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*base.height)) := fun q hq => by
      rw [mem_ball_zero_iff]
      exact hq.2.trans (radius_lt_disc R)
    have himg : base.disc '' {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R.value} =
        (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*base.height)) => base.disc q.val) ''
          {q | 0 < ‖q.val‖ ∧ ‖q.val‖ < R.value} := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hsub hq⟩, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.val, hq, rfl⟩
    rw [himg]
    refine base.disc_open.isOpenMap _ ?_
    exact (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)⟩
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem endOpen_eq {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) :
    (endOpen R : Set (Open P)) = openProjection P ⁻¹'
      (base.disc '' {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R.value}) := rfl
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def endMk {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) (v : RealFibre) : endOpen R :=
  ⟨openMk P (base.cusp (toBaseStrip R ζ)) v, by
    change base.projection (base.cusp (toBaseStrip R ζ)) ∈
      base.disc '' {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < R.value}
    rw [base.cusp_projection]
    exact ⟨_, exp_mem_annulus R ζ, rfl⟩⟩
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem endMk_val {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) (v : RealFibre) :
    (endMk R ζ v).val = openMk P (base.cusp ⟨ζ.val, lt_of_le_of_lt P.cusp_smaller (lt_trans R.cusp_small ζ.property)⟩) v := rfl
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem endMk_surjective {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) :
    Function.Surjective (fun p : LogStrip (cuspHeight (periods R)) × RealFibre => endMk R p.1 p.2) := by
  rintro ⟨y, hy⟩
  obtain ⟨⟨z, x⟩, rfl⟩ := openMk_surjective' P y
  obtain ⟨q, hq, hqz⟩ := hy
  change base.disc q = base.projection z at hqz
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq.1
  have hpi := Real.pi_pos
  let ζ₀ : ℂ := Complex.log q / (2*Real.pi*Complex.I)
  have hexp : Complex.exp (2*Real.pi*Complex.I*ζ₀) = q := by
    rw [mul_div_cancel₀ _ cuspPhase_ne_zero, Complex.exp_log hq0]
  have him : cuspHeight (periods R) < ζ₀.im := by
    change -Real.log R.value/(2*Real.pi) < ζ₀.im
    rw [cuspLog_im]
    have := Real.log_lt_log hq.1 hq.2
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  let ζ : LogStrip (cuspHeight (periods R)) := ⟨ζ₀, him⟩
  have hproj : base.projection (base.cusp (toBaseStrip R ζ)) = base.projection z := by
    rw [base.cusp_projection]
    change base.disc (Complex.exp (2*Real.pi*Complex.I*ζ₀)) = _
    rw [hexp, hqz]
  obtain ⟨g, hg⟩ := (base.orbit_fibres _ _).1 hproj
  obtain ⟨x', hx'⟩ := openMk_base' P g⁻¹ z x
  have hz : base.action g⁻¹ z = base.cusp (toBaseStrip R ζ) := by
    rw [← hg, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  refine ⟨(ζ, x'), Subtype.ext ?_⟩
  change openMk P (base.cusp (toBaseStrip R ζ)) x' = openMk P z x
  rw [hx', hz]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def endAtlas {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : Atlas (Fin 3 → ℂ) (endOpen R) :=
  letI := (openAtlas P).charts
  haveI := (openAtlas P).manifold
  ⟨inferInstance, inferInstance⟩
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem endAtlas_charts {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) :
    (endAtlas R).charts = (by letI := (openAtlas P).charts; exact inferInstance) := rfl
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Logarithmic

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B}

/-- The corrected period matrix `G(ζ) = -ζ B + C(e^{2πiζ})`. -/
private def graph (P : Input D base) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -ζ • D.block.map (Int.cast : ℤ → ℂ) + P.correction.value (Complex.exp (2*Real.pi*Complex.I*ζ))

private theorem matrix_apply (P : Input D base) (ζ : ℂ) (w : ComplexFibre) :
    P.extension.matrix ζ w = (graph P ζ).mulVec w.1 + w.2 := by
  rw [P.extension.formula]
  rfl

private theorem graph_periods {P : Input D base} (R : Radius P) (ζ : ℂ) :
    cuspGraphMatrix (periods R) ζ = graph P ζ := by
  change -ζ • (-D.fan.block).map (Int.cast : ℤ → ℂ) +
      ((1:ℝ):ℂ) • P.correction.value (Complex.exp (2*Real.pi*Complex.I*ζ)) = _
  rw [D.fan_block, neg_neg, Complex.ofReal_one, one_smul]
  rfl

private theorem graph_unit {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) :
    IsUnit ((graph P ζ.val).map Complex.im).det := by
  rw [← graph_periods R]
  exact (periods R).nondegenerate ζ.val ζ.property

/-- The real solution `(z, y)` of `G z + y = u`. -/
private def solve (G : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) : RealFibre :=
  ((G.map Complex.im)⁻¹.mulVec (fun i => (u i).im),
    fun i => (u i).re - ((G.map Complex.re).mulVec ((G.map Complex.im)⁻¹.mulVec (fun i => (u i).im))) i)

private theorem mulVec_real (G : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℝ) (i : Fin 2) :
    G.mulVec (fun j => (z j : ℂ)) i =
      ((G.map Complex.re).mulVec z i : ℂ) + ((G.map Complex.im).mulVec z i : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Fin.sum_univ_two]

private theorem solve_spec (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsUnit (G.map Complex.im).det)
    (u : Fin 2 → ℂ) :
    G.mulVec (fun i => ((solve G u).1 i : ℂ)) + (fun i => ((solve G u).2 i : ℂ)) = u := by
  funext i
  rw [Pi.add_apply, mulVec_real]
  simp only [solve, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  apply Complex.ext <;> simp

private theorem solve_unique (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsUnit (G.map Complex.im).det)
    (v : RealFibre) (u : Fin 2 → ℂ)
    (h : G.mulVec (fun i => (v.1 i : ℂ)) + (fun i => (v.2 i : ℂ)) = u) : v = solve G u := by
  have him : ∀ i, (u i).im = (G.map Complex.im).mulVec v.1 i := by
    intro i
    rw [← h, Pi.add_apply, mulVec_real]
    simp
  have hre : ∀ i, (u i).re = (G.map Complex.re).mulVec v.1 i + v.2 i := by
    intro i
    rw [← h, Pi.add_apply, mulVec_real]
    simp
  have h1 : v.1 = (G.map Complex.im)⁻¹.mulVec (fun i => (u i).im) := by
    rw [show (fun i => (u i).im) = (G.map Complex.im).mulVec v.1 from funext him,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  refine Prod.ext h1 ?_
  funext i
  simp only [solve]
  rw [← h1, hre]
  ring

/-- Two classes of logarithmic points of the end agree exactly when the points differ by a
peripheral power `n` acting by `(z, y) ↦ (z, y + n B z)`, the translation `k(n)` and a lattice
vector. -/
private theorem endMk_eq_iff {P : Input D base} (R : Radius P) (ζ ζ' : LogStrip (cuspHeight (periods R)))
    (v v' : RealFibre) :
    endMk R ζ v = endMk R ζ' v' ↔ ∃ n : ℤ, ζ.val = ζ'.val + n ∧ ∃ k : K,
      v = shearFibre D n v' + realCoordinates D (positivePolynomial D.affine n) +
        realCoordinates D (latticeInclusion k) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  rw [Subtype.ext_iff]
  change DiagonalQuotient.quotient _ _ _ (base.cusp (toBaseStrip R ζ), torusMk ((realCoordinates D).symm v)) =
    DiagonalQuotient.quotient _ _ _ (base.cusp (toBaseStrip R ζ'), torusMk ((realCoordinates D).symm v')) ↔ _
  rw [DiagonalQuotient.quotient_eq_iff]
  have htorus : ∀ n : ℤ, affineTorusAction D.affine (base.peripheral ^ n)
      (torusMk ((realCoordinates D).symm v')) = torusMk ((realCoordinates D).symm
        (shearFibre D n v' + realCoordinates D (positivePolynomial D.affine n))) := by
    intro n
    rw [MarkedLatticeExtension.affineTorusAction_apply, torusLinearAction_mk, base.peripheral_eq,
      cocycle_peripheral_zpow, ← map_add]
    congr 1
    apply (realCoordinates D).injective
    rw [LinearEquiv.apply_symm_apply, map_add, coords_peripheral_zpow, LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · rintro ⟨g, hg⟩
    have h1 : base.action g (base.cusp (toBaseStrip R ζ')) = base.cusp (toBaseStrip R ζ) :=
      congrArg Prod.fst hg
    have h2 : affineTorusAction D.affine g (torusMk ((realCoordinates D).symm v')) =
        torusMk ((realCoordinates D).symm v) := congrArg Prod.snd hg
    obtain ⟨n, rfl, hn⟩ := (base.precise g _ _).1 h1
    refine ⟨n, hn, ?_⟩
    rw [htorus] at h2
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.1 h2
    refine ⟨k, ?_⟩
    have hv : (realCoordinates D).symm v = (realCoordinates D).symm
        (shearFibre D n v' + realCoordinates D (positivePolynomial D.affine n)) +
          latticeInclusion k := by
      rw [hk]
      abel
    calc v = realCoordinates D ((realCoordinates D).symm v) := by
          rw [LinearEquiv.apply_symm_apply]
      _ = _ := by rw [hv, map_add, LinearEquiv.apply_symm_apply]
  · rintro ⟨n, hn, k, hv⟩
    refine ⟨base.peripheral ^ n, Prod.ext ?_ ?_⟩
    · exact (base.precise _ _ _).2 ⟨n, rfl, hn⟩
    · change affineTorusAction D.affine (base.peripheral ^ n)
        (torusMk ((realCoordinates D).symm v')) = torusMk ((realCoordinates D).symm v)
      rw [htorus, hv]
      conv_rhs => rw [map_add (realCoordinates D).symm (shearFibre D n v' +
        realCoordinates D (positivePolynomial D.affine n)), LinearEquiv.symm_apply_apply,
        map_add torusMk, torusMk_latticeInclusion, add_zero]

/-- The inverse of the logarithmic identification on logarithmic points:
`(ζ, w) ↦ [cusp ζ, v]` with `M(ζ)(v - k(ζ)) = w`. -/
private def logInverse {P : Input D base} (R : Radius P)
    (p : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) : endOpen R :=
  endMk R p.1 (solve (graph P p.1.val) (p.2 + P.extension.matrix p.1.val (polynomial D p.1.val)))

private theorem embed_eq (v : RealFibre) : (normalizedRealForm 2).embed v =
    ((fun i => (v.1 i : ℂ)), fun i => (v.2 i : ℂ)) := rfl

private theorem solve_period {P : Input D base} (R : Radius P)
    (p : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) :
    P.extension.matrix p.1.val ((normalizedRealForm 2).embed
      (solve (graph P p.1.val) (p.2 + P.extension.matrix p.1.val (polynomial D p.1.val))) -
        polynomial D p.1.val) = p.2 := by
  rw [map_sub, matrix_apply P p.1.val ((normalizedRealForm 2).embed _), embed_eq,
    solve_spec _ (graph_unit R p.1)]
  abel

private theorem logInverse_endMk {P : Input D base} (R : Radius P)
    (ζ : LogStrip (cuspHeight (periods R))) (v : RealFibre) :
    logInverse R (ζ, P.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D ζ.val)) =
      endMk R ζ v := by
  unfold logInverse
  congr 1
  symm
  apply solve_unique _ (graph_unit R ζ)
  rw [map_sub, sub_add_cancel, matrix_apply]
  rfl

private theorem solve_zero (G : Matrix (Fin 2) (Fin 2) ℂ) : solve G 0 = 0 := by
  have h0 : (fun i => ((0 : Fin 2 → ℂ) i).im) = 0 := by funext i; simp
  refine Prod.ext ?_ ?_
  · change (G.map Complex.im)⁻¹.mulVec (fun i => ((0 : Fin 2 → ℂ) i).im) = 0
    rw [h0, Matrix.mulVec_zero]
  · change (fun i => ((0 : Fin 2 → ℂ) i).re - ((G.map Complex.re).mulVec
      ((G.map Complex.im)⁻¹.mulVec (fun i => ((0 : Fin 2 → ℂ) i).im))) i) = 0
    rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    funext i
    simp

private theorem logInverse_fibres {P : Input D base} (R : Radius P)
    (p q : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) :
    cuspLogMk (periods R) p = cuspLogMk (periods R) q ↔ logInverse R p = logInverse R q := by
  change Quotient.mk _ p = Quotient.mk _ q ↔ _
  rw [Quotient.eq]
  set vp := solve (graph P p.1.val) (p.2 + P.extension.matrix p.1.val (polynomial D p.1.val))
  set vq := solve (graph P q.1.val) (q.2 + P.extension.matrix q.1.val (polynomial D q.1.val))
  have hp := solve_period R p
  have hq := solve_period R q
  change _ ↔ endMk R p.1 vp = endMk R q.1 vq
  constructor
  · rintro ⟨k, n, m, h1, h2⟩
    rw [graph_periods] at h2
    change endMk R p.1 vp = endMk R q.1 vq
    rw [endMk_eq_iff]
    refine ⟨-k, by rw [h1]; push_cast; ring, ?_⟩
    set ℓ := vp - shearFibre D (-k) vq - realCoordinates D (positivePolynomial D.affine ((-k : ℤ) : ℝ))
    have hu := untwist P q.1.val (-k) vq ℓ
    have hsum : shearFibre D (-k) vq + realCoordinates D (positivePolynomial D.affine ((-k : ℤ) : ℝ)) + ℓ =
        vp := by simp only [ℓ]; abel
    have hpk : q.1.val + ((-k : ℤ) : ℂ) = p.1.val := by rw [h1]; push_cast; ring
    rw [hsum, hpk, hp, hq] at hu
    change p.2 = q.2 + _ + graph P p.1.val *ᵥ _ at hu
    rw [h2] at hu
    have h0 : graph P p.1.val *ᵥ (fun i => (((ℓ.1 i + m i : ℝ)) : ℂ)) +
        (fun i => (((ℓ.2 i + n i : ℝ)) : ℂ)) = 0 := by
      have e1 : (fun i => (((ℓ.1 i + m i : ℝ)) : ℂ)) = (fun i => (ℓ.1 i : ℂ)) + fun i => (m i : ℂ) := by
        funext i; simp
      have e2 : (fun i => (((ℓ.2 i + n i : ℝ)) : ℂ)) = (fun i => (ℓ.2 i : ℂ)) + fun i => (n i : ℂ) := by
        funext i; simp
      rw [e1, e2, Matrix.mulVec_add]
      have := congrArg (fun x => x - p.2) hu
      simp only [sub_self] at this
      rw [this]
      abel
    have hsol := solve_unique _ (graph_unit R p.1) ((fun i => ℓ.1 i + m i), fun i => ℓ.2 i + n i) 0 h0
    rw [solve_zero] at hsol
    have hl1 : ℓ.1 = fun i => ((-m i : ℤ) : ℝ) := by
      funext i
      have := congrFun (congrArg Prod.fst hsol) i
      simp only [Prod.fst_zero, Pi.zero_apply] at this
      push_cast
      linarith
    have hl2 : ℓ.2 = fun i => ((-n i : ℤ) : ℝ) := by
      funext i
      have := congrFun (congrArg Prod.snd hsol) i
      simp only [Prod.snd_zero, Pi.zero_apply] at this
      push_cast
      linarith
    refine ⟨D.coordinates.symm (fun i => -m i, fun i => -n i), ?_⟩
    rw [realCoordinates_lattice, AddEquiv.apply_symm_apply]
    rw [← hsum]
    congr 1
    exact Prod.ext hl1 hl2
  · intro h
    rw [endMk_eq_iff] at h
    obtain ⟨N, hN, kK, hv⟩ := h
    have hu := untwist P q.1.val N vq (realCoordinates D (latticeInclusion kK))
    rw [← hv, ← hN, hp, hq, realCoordinates_lattice] at hu
    refine ⟨-N, fun i => -(D.coordinates kK).2 i, fun i => -(D.coordinates kK).1 i, ?_, ?_⟩
    · rw [hN]; push_cast; ring
    · rw [graph_periods]
      change p.2 = q.2 + _ + graph P p.1.val *ᵥ _ at hu
      rw [hu]
      have e1 : (fun j => (((fun i => -(D.coordinates kK).1 i) j : ℤ) : ℂ)) =
          -(fun i => (((D.coordinates kK).1 i : ℝ) : ℂ)) := by funext i; simp
      have e2 : (fun j => (((fun i => -(D.coordinates kK).2 i) j : ℤ) : ℂ)) =
          -(fun i => (((D.coordinates kK).2 i : ℝ) : ℂ)) := by funext i; simp
      rw [e1, e2, Matrix.mulVec_neg]
      abel

/-- The elementary maps `w ↦ w₁ⱼ eᵢ`. -/
private def elemCLM (i j : Fin 2) : ComplexFibre →L[ℂ] (Fin 2 → ℂ) :=
  (ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) i).comp
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))

private theorem matrix_decompose (P : Input D base) (ζ : ℂ) :
    P.extension.matrix ζ = graph P ζ 0 0 • elemCLM 0 0 + graph P ζ 0 1 • elemCLM 0 1 +
      graph P ζ 1 0 • elemCLM 1 0 + graph P ζ 1 1 • elemCLM 1 1 +
        ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [matrix_apply]
  funext k
  fin_cases k <;>
  simp [elemCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] <;> ring

private theorem graph_entry_differentiableOn (P : Input D base) (i j : Fin 2) :
    DifferentiableOn ℂ (fun ζ => graph P ζ i j) {w : ℂ | P.cuspHeight < w.im} := by
  have hexp : DifferentiableOn ℂ (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ))
      {w : ℂ | P.cuspHeight < w.im} := by fun_prop
  have hmaps : Set.MapsTo (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ))
      {w : ℂ | P.cuspHeight < w.im} (Metric.ball 0 P.correction.radius) := by
    intro ζ hζ
    rw [mem_ball_zero_iff]
    exact P.extension.disc ⟨ζ, hζ⟩
  have hC : DifferentiableOn ℂ (fun q => P.correction.value q i j) (Metric.ball 0 P.correction.radius) :=
    (P.correction.holomorphic i j).differentiableOn
  have h2 := hC.comp hexp hmaps
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ => -ζ * (D.block i j : ℂ)) {w : ℂ | P.cuspHeight < w.im} := by
    fun_prop
  refine (h1.add h2).congr fun ζ _ => ?_
  simp [graph, Function.comp_apply]

private theorem matrix_differentiableOn (P : Input D base) :
    DifferentiableOn ℂ (fun ζ => P.extension.matrix ζ) {w : ℂ | P.cuspHeight < w.im} := by
  have h := fun i j => (graph_entry_differentiableOn P i j).smul_const (elemCLM i j)
  have hs := ((((h 0 0).add (h 0 1)).add (h 1 0)).add (h 1 1)).add_const
    (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
  refine hs.congr fun ζ _ => ?_
  exact matrix_decompose P ζ

/-- The corrected period matrices along the cusp form a quotient frame of the period family. -/
private def cuspFrame (P : Input D base) : QuotientFrame P.extension.periods where
  domain := ⟨(cuspChart base P.cuspHeight P.cusp_smaller).source,
    (cuspChart base P.cuspHeight P.cusp_smaller).open_source⟩
  matrix z := P.extension.matrix (cuspChart base P.cuspHeight P.cusp_smaller z)
  holomorphic := by
    letI := base.coverAtlas.charts
    have h1 : ContDiffOn ℂ 1 (fun ζ => P.extension.matrix ζ) {w : ℂ | P.cuspHeight < w.im} :=
      contDiffOn_one_of_complex_differentiable (isOpen_lt continuous_const Complex.continuous_im)
        (matrix_differentiableOn P)
    exact h1.contMDiffOn.comp (cuspChart_holOn base P.cuspHeight P.cusp_smaller).1
      (fun z hz => (cuspChart base P.cuspHeight P.cusp_smaller).map_source hz)
  surjective := by
    intro b _ u
    refine ⟨(0, u), ?_⟩
    rw [matrix_apply]
    simp
  kernel := by
    rintro b ⟨ζ, hζ, rfl⟩
    rw [cuspChart_apply]
    exact (P.extension.cusp_kernel ⟨ζ.val, hζ⟩).symm

/-- The period chart of the open piece along the cusp. -/
private def cuspPeriodChart (P : Input D base) :
    OpenPartialHomeomorph (S × RealFibre) (ℂ × (Fin 2 → ℂ)) :=
  periodChart P.extension.periods (cuspFrame P) (cuspChart base P.cuspHeight P.cusp_smaller)
    (fun _ h => h)

private theorem cuspPeriodChart_hol (P : Input D base) :
    HolOn (vectorAtlas P.extension.periods).charts (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) _)
      (cuspPeriodChart P) (cuspPeriodChart P).source ∧
    HolOn (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) _) (vectorAtlas P.extension.periods).charts
      (cuspPeriodChart P).symm (cuspPeriodChart P).target :=
  vectorAtlas_chart P.extension.periods (cuspFrame P) (cuspChart base P.cuspHeight P.cusp_smaller)
    (fun _ h => h) (cuspChart_holOn base P.cuspHeight P.cusp_smaller).1
    (cuspChart_holOn base P.cuspHeight P.cusp_smaller).2

/-- The polynomial period `A(ζ) = M(ζ) k(ζ)`. -/
private def polyPeriod (P : Input D base) (ζ : ℂ) : Fin 2 → ℂ :=
  P.extension.matrix ζ (polynomial D ζ)

private theorem polyPeriod_differentiableOn {P : Input D base} (R : Radius P) :
    DifferentiableOn ℂ (polyPeriod P) (logStripOpen (cuspHeight (periods R))) := by
  have hsub : (logStripOpen (cuspHeight (periods R)) : Set ℂ) ⊆ {w : ℂ | P.cuspHeight < w.im} :=
    fun w hw => lt_trans R.cusp_small hw
  have hpoly : Differentiable ℂ (polynomial D) := by
    unfold polynomial
    fun_prop
  exact ((matrix_differentiableOn P).mono hsub).clm_apply hpoly.differentiableOn

/-- The logarithmic points `(ζ, w)` as points `(cusp ζ, v)` of the cover: `σ(ζ, w)` is the cover
point with period chart value `(ζ, w + A(ζ))`. -/
private def coverPoint {P : Input D base} (R : Radius P)
    (p : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) : S × RealFibre :=
  (cuspPeriodChart P).symm (p.1.val, p.2 + polyPeriod P p.1.val)

private theorem coverPoint_eq {P : Input D base} (R : Radius P)
    (p : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) :
    coverPoint R p = (base.cusp (toBaseStrip R p.1),
      solve (graph P p.1.val) (p.2 + P.extension.matrix p.1.val (polynomial D p.1.val))) := by
  have hz : p.1.val ∈ (cuspChart base P.cuspHeight P.cusp_smaller).target :=
    lt_trans R.cusp_small p.1.property
  unfold coverPoint cuspPeriodChart
  refine (periodChart_symm_apply _ _ _ _ _ hz _).trans ?_
  have hb : (cuspChart base P.cuspHeight P.cusp_smaller).symm p.1.val =
      base.cusp (toBaseStrip R p.1) := cuspChart_symm_apply _ _ _ _ _
  refine Prod.ext hb ?_
  change (frameRealEquiv P.extension.periods (cuspFrame P) _ _).symm _ = _
  apply solve_unique _ (graph_unit R p.1)
  have hmt := (cuspChart base P.cuspHeight P.cusp_smaller).map_target hz
  have hx := (frameRealEquiv P.extension.periods (cuspFrame P)
    ((cuspChart base P.cuspHeight P.cusp_smaller).symm p.1.val) hmt).apply_symm_apply
      (p.2 + polyPeriod P p.1.val)
  replace hx := (frameRealEquiv_apply P.extension.periods (cuspFrame P) _ hmt _).symm.trans hx
  have h2 : P.extension.matrix p.1.val ((normalizedRealForm 2).embed
      ((frameRealEquiv P.extension.periods (cuspFrame P)
        ((cuspChart base P.cuspHeight P.cusp_smaller).symm p.1.val) hmt).symm
          (p.2 + polyPeriod P p.1.val))) = p.2 + polyPeriod P p.1.val := by
    have h3 := hx
    change P.extension.matrix (cuspChart base P.cuspHeight P.cusp_smaller
      ((cuspChart base P.cuspHeight P.cusp_smaller).symm p.1.val)) _ = _ at h3
    rwa [(cuspChart base P.cuspHeight P.cusp_smaller).right_inv hz] at h3
  rw [matrix_apply] at h2
  exact h2

/-- The map `σ` is a holomorphic local diffeomorphism. -/
private theorem coverPoint_localDiffeomorph {P : Input D base} (R : Radius P) :
    letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
    letI := (vectorAtlas P.extension.periods).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 (coverPoint R) := by
  letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
  haveI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).manifold
  letI := (vectorAtlas P.extension.periods).charts
  haveI := (vectorAtlas P.extension.periods).manifold
  intro p
  let hA := polyPeriod_differentiableOn R
  let T := (logarithmicTranslation (cuspHeight (periods R)) (polyPeriod P) hA).symm
  have hT := Bihol.symm _ _ (logarithmicTranslation_biholomorphic (cuspHeight (periods R))
    (polyPeriod P) hA)
  let ι := chartAt (ℂ × (Fin 2 → ℂ)) (T p)
  have hι := StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, ℂ × (Fin 2 → ℂ)))
    (T p)
  have hι1 : ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 ι ι.source :=
    contMDiffOn_of_mem_maximalAtlas hι
  have hι2 : ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 ι.symm ι.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hι
  obtain ⟨hc1, hc2⟩ := cuspPeriodChart_hol P
  let Φ := (T.toOpenPartialHomeomorph.trans ι).trans (cuspPeriodChart P).symm
  have hΦ : ∀ q, Φ q = coverPoint R q := fun q => rfl
  let Ψ : PartialDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ))
      (LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) (S × RealFibre) 1 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := by
        refine hc2.comp (hι1.comp hT.1.contMDiffOn ?_) ?_
        · intro q hq
          exact hq.1.2
        · intro q hq
          exact hq.2
      contMDiffOn_invFun := by
        change ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
          (T.symm ∘ ι.symm ∘ cuspPeriodChart P) Φ.target
        have h1 : ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
            (cuspPeriodChart P) (cuspPeriodChart P).source := hc1
        have hTs : ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 T.symm Set.univ :=
          (hT.2 : ContMDiff 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 T.symm).contMDiffOn
        have h2 : ContMDiffOn 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
            (ι.symm ∘ cuspPeriodChart P)
            ((cuspPeriodChart P).source ∩ cuspPeriodChart P ⁻¹' ι.target) :=
          hι2.comp (h1.mono Set.inter_subset_left) (fun q hq => hq.2)
        exact (hTs.comp h2 (fun _ _ => trivial)).mono (fun q hq => ⟨hq.1, hq.2.1⟩) }
  refine ⟨Ψ, ?_, fun q _ => rfl⟩
  refine ⟨⟨trivial, show T p ∈ ι.source from mem_chart_source (ℂ × (Fin 2 → ℂ)) (T p)⟩, ?_⟩
  change ι (T p) ∈ (cuspPeriodChart P).target
  exact ⟨lt_trans R.cusp_small p.1.property, trivial⟩

private theorem logInverse_val {P : Input D base} (R : Radius P)
    (p : LogStrip (cuspHeight (periods R)) × (Fin 2 → ℂ)) :
    (logInverse R p).val = openMk P (coverPoint R p).1 (coverPoint R p).2 := by
  rw [coverPoint_eq]
  rfl

private theorem logInverse_localDiffeomorph {P : Input D base} (R : Radius P) :
    letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
    letI := (endAtlas R).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1 (logInverse R) := by
  letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
  letI := (vectorAtlas P.extension.periods).charts
  letI := (openAtlas P).charts
  haveI := (openAtlas P).manifold
  intro p
  have hσ := coverPoint_localDiffeomorph R p
  have hO := (openAtlas_local P).1 (coverPoint R p)
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1
      ((fun q : S × RealFibre => openMk P q.1 q.2) ∘ coverPoint R) p :=
    hσ.comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := Open P) hO
  have heq : (fun q : S × RealFibre => openMk P q.1 q.2) ∘ coverPoint R =
      Subtype.val ∘ logInverse R := funext fun q => (logInverse_val R q).symm
  rw [heq] at hcomp
  exact ComplexGeometry.cusp_localDiffeomorph_cancel (g := Subtype.val) Subtype.val_injective hcomp
    (ComplexManifold.open_inclusion (endOpen R) (logInverse R p))

private theorem logInverse_surjective {P : Input D base} (R : Radius P) :
    Function.Surjective (logInverse R) := by
  intro y
  obtain ⟨⟨ζ, v⟩, rfl⟩ := endMk_surjective R y
  exact ⟨_, logInverse_endMk R ζ v⟩

private theorem logInverse_isQuotientMap {P : Input D base} (R : Radius P) :
    IsQuotientMap (logInverse R) := by
  letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
  letI := (endAtlas R).charts
  have h := logInverse_localDiffeomorph R
  exact (IsOpenQuotientMap.mk (logInverse_surjective R) (IsLocalDiffeomorph.contMDiff h).continuous
    (IsLocalDiffeomorph.isOpenMap h)).isQuotientMap

/-- Two quotient maps with the same fibres have homeomorphic targets. -/
private def quotientComparison' {X Q₁ Q₂ : Type*} [TopologicalSpace X] [TopologicalSpace Q₁]
    [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂} (h₁ : IsQuotientMap q₁)
    (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c) : Q₁ ≃ₜ Q₂ where
  toFun y := q₂ (surjInv h₁.surjective y)
  invFun y := q₁ (surjInv h₂.surjective y)
  left_inv y := by
    change q₁ (surjInv h₂.surjective (q₂ (surjInv h₁.surjective y))) = y
    rw [(h _ _).2 (surjInv_eq h₂.surjective _), surjInv_eq h₁.surjective]
  right_inv y := by
    change q₂ (surjInv h₁.surjective (q₁ (surjInv h₂.surjective y))) = y
    rw [(h _ _).1 (surjInv_eq h₁.surjective _), surjInv_eq h₂.surjective]
  continuous_toFun := by
    rw [h₁.continuous_iff]
    refine h₂.continuous.congr fun x => ?_
    exact ((h _ _).1 (surjInv_eq h₁.surjective (q₁ x)).symm)
  continuous_invFun := by
    rw [h₂.continuous_iff]
    refine h₁.continuous.congr fun x => ?_
    exact ((h _ _).2 (surjInv_eq h₂.surjective (q₂ x)).symm)

private theorem quotientComparison'_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : quotientComparison' h₁ h₂ h (q₁ x) = q₂ x :=
  (h _ _).1 (surjInv_eq h₁.surjective (q₁ x))

private theorem quotientComparison'_symm_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : (quotientComparison' h₁ h₂ h).symm (q₂ x) = q₁ x :=
  (h _ _).2 (surjInv_eq h₂.surjective (q₂ x))

end Logarithmic

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def logarithmicIdentification {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : endOpen R ≃ₜ CuspLogQuotient (periods R) :=
  (quotientComparison' (q₁ := cuspLogMk (periods R)) isQuotientMap_quotient_mk'
    (logInverse_isQuotientMap R) (logInverse_fibres R)).symm
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem logarithmicIdentification_values {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) (v : RealFibre) :
    logarithmicIdentification R (endMk R ζ v) =
      cuspLogMk (periods R) (ζ,P.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D ζ.val)) ∧
    Bihol (endAtlas R).charts (cuspLogAtlas (periods R)).charts (logarithmicIdentification R) := by
  have hval : ∀ p, logarithmicIdentification R (logInverse R p) = cuspLogMk (periods R) p :=
    fun p => quotientComparison'_symm_apply (q₁ := cuspLogMk (periods R)) isQuotientMap_quotient_mk'
      (logInverse_isQuotientMap R) (logInverse_fibres R) p
  have hval' : ∀ p, (logarithmicIdentification R).symm (cuspLogMk (periods R) p) = logInverse R p :=
    fun p => quotientComparison'_apply (q₁ := cuspLogMk (periods R)) isQuotientMap_quotient_mk'
      (logInverse_isQuotientMap R) (logInverse_fibres R) p
  refine ⟨?_, ?_⟩
  · rw [← logInverse_endMk]
    exact hval _
  letI := (logProductAtlas (F := Fin 2 → ℂ) (cuspHeight (periods R))).charts
  letI := (endAtlas R).charts
  letI := (cuspLogAtlas (periods R)).charts
  have hL := logInverse_localDiffeomorph R
  have hC := cuspLogMk_localBiholomorphic (periods R)
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨p, rfl⟩ := logInverse_surjective R y
    have h : ContMDiffAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
        (logarithmicIdentification R ∘ logInverse R) p :=
      ((IsLocalDiffeomorph.contMDiff hC) p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => hval q)
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hL p) h
  · obtain ⟨p, rfl⟩ : ∃ p, cuspLogMk (periods R) p = y := Quotient.exists_rep y
    have h : ContMDiffAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) 1
        ((logarithmicIdentification R).symm ∘ cuspLogMk (periods R)) p :=
      ((IsLocalDiffeomorph.contMDiff hL) p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => hval' q)
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hC p) h
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def attachment {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : endOpen R ≃ₜ puncturedOpen D.fan (scaledCorrection P.correction 1) R.value R.smaller :=
  (logarithmicIdentification R).trans (Classical.choose
    (punctured_uniformization D.fan P.correction R.value R.smaller 1 R.filling 1 (by norm_num)))
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem attachment_exponential {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) (v : RealFibre) :
    (attachment R (endMk R ζ v)).val =
      filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller
        (denseTorusPoint D.fan R.value (cuspExpPoint (periods R)
          (ζ,P.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D ζ.val)))) := by
  have h := Classical.choose_spec
    (punctured_uniformization D.fan P.correction R.value R.smaller 1 R.filling 1 (by norm_num))
  change ((Classical.choose (punctured_uniformization D.fan P.correction R.value R.smaller 1
    R.filling 1 (by norm_num))) (logarithmicIdentification R (endMk R ζ v))).val = _
  rw [(logarithmicIdentification_values R ζ v).1]
  exact (h.2 _).1
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem attachment_bihol {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) :
    letI := (capAtlas R).charts
    Bihol (endAtlas R).charts (inferInstance : ChartedSpace (Fin 3 → ℂ)
      (puncturedOpen D.fan (scaledCorrection P.correction 1) R.value R.smaller)) (attachment R) := by
  letI := (capAtlas R).charts
  have h := Classical.choose_spec
    (punctured_uniformization D.fan P.correction R.value R.smaller 1 R.filling 1 (by norm_num))
  exact Bihol.trans _ _ _ (logarithmicIdentification_values R
    (stripPoint (cuspHeight (periods R)) 0) 0).2 h.1
end AnalyticAssembly

end RealizationFunctor
