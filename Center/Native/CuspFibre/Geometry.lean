/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Divisor
import Center.Native.ToricCap.Collar
import Center.Native.BaseCuspEnd
import Center.Native.BaseSphere
import Center.Native.CompactCore
import Center.Native.CuspEndProper
import Center.Native.CuspStabilizer
import Center.Native.ToricClosed
import Center.Native.ToricCap.Projection
import Center.Native.CuspFibre.Topology
import Center.Native.LerayPage
import Lib.Topology.Compactification.OnePoint.EndBasis
import Lib.Topology.Gluing.CompletePreimage
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Retraction
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# The native cusp cap is the standard marked `A₂` model

The periodic fan, the character charts and the translation action of the native toric cusp
cap are those of the standard model `Geometry.Toric.A2`. The identity on each chart therefore
identifies the native threefold with the model threefold (`nativeYEquiv`), the native cap with
the model cap (`nativeCapEquiv`), the central fibres (`nativeFibreEquiv`) and the divisors of
the ray `(0,0,1)` (`nativeDivisorEquiv`), preserving the height, the deck translations and
the zero rays. The established construction of the native cap — Hausdorffness, open chart
embeddings, freeness and proper discontinuity of the action on the tube, compactness of the
inner cap with its two compact representatives — supplies the model hypotheses
(`nativeModelHypotheses`).

The native collar's logarithmic coordinates have real exponent `(−z₁ log r, z₀ log r) = −(log r) B₀ z`
and angular exponent `2πi y` (`native_log_exponent`), so the native collar is the model's sector
marking composed with the affine isotopy of `F` (`native_marking`).  The identifications transport
the metrics and the local contractibility of the model's central fibre and tubes to the native
ones (`native_local_topology`), and the model's Clemens retraction to a compatible retraction of
the native cap onto its central fibre (`nativeRetraction`).

The base orbifold `ℍ/Γ` is locally compact Hausdorff with the cusp end `baseCuspEnd (1/2)` an
open embedded cylinder whose deep tails have compact complements and closed closures
(`native_base_inputs`): the tails are the images of horoballs, the complement of a tail lies
in the image of the compact core of the quadrilateral, and the saturation of a closed horoball
is closed.  The closed family `X_ℓ` is the open gluing of the open centre and the toric cap:
the cap inclusion is an open embedding, every point over the deep cusp set lies in the cap, and
a cap point lies over the cusp set of depth `ε` exactly when its height has modulus below `ε`
(`native_gluing_inputs`).  Hence the complete preimage of the cusp set of depth `ε` under the
projection of `X_ℓ` is the tube `{|t| < ε}` of the cap (`nativeTubeHomeo`), by the literal cap
inclusion, restricting on the central fibre to the identification of `W` with the point fibre
(`nativeTubeHomeo_fibre_square`); the tubes inherit the metrics and local contractibility.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open ToricCap

/-! ### The threefolds -/

/-- The identity on chart points, from the model threefold to the native threefold. -/
def toNative : _root_.Geometry.Toric.A2.Y → Threefold :=
  Quotient.map' id fun _ _ h => h

/-- The identity on chart points, from the native threefold to the model threefold. -/
def ofNative : Threefold → _root_.Geometry.Toric.A2.Y :=
  Quotient.map' id fun _ _ h => h

theorem toNative_chart (σ : _root_.Geometry.Toric.A2.Tri) (x : _root_.Geometry.Toric.A2.C3) :
    toNative (_root_.Geometry.Toric.A2.chart σ x) = ToricCap.chart σ x := rfl

theorem ofNative_chart (σ : Tri) (x : Fin 3 → ℂ) :
    ofNative (ToricCap.chart σ x) = _root_.Geometry.Toric.A2.chart σ x := rfl

theorem ofNative_toNative (y : _root_.Geometry.Toric.A2.Y) : ofNative (toNative y) = y := by
  induction y using Quotient.inductionOn with
  | h p => rfl

theorem toNative_ofNative (y : Threefold) : toNative (ofNative y) = y := by
  induction y using Threefold.ind with
  | h σ x => rfl

theorem continuous_toNative : Continuous toNative := by
  unfold toNative
  exact Continuous.quotient_map' continuous_id _

theorem continuous_ofNative : Continuous ofNative := by
  unfold ofNative
  exact Continuous.quotient_map' continuous_id _

/-- The native threefold is the model threefold: the identity on every chart. -/
def nativeYEquiv : _root_.Geometry.Toric.A2.Y ≃ₜ _root_.Center.Native.ToricCap.Threefold where
  toFun := toNative
  invFun := ofNative
  left_inv := ofNative_toNative
  right_inv := toNative_ofNative
  continuous_toFun := continuous_toNative
  continuous_invFun := continuous_ofNative

theorem nativeYEquiv_chart (σ : _root_.Geometry.Toric.A2.Tri) (x : _root_.Geometry.Toric.A2.C3) : nativeYEquiv (_root_.Geometry.Toric.A2.chart σ x) = _root_.Center.Native.ToricCap.chart σ x := rfl

theorem nativeYEquiv_symm_chart (σ : Tri) (x : Fin 3 → ℂ) :
    nativeYEquiv.symm (ToricCap.chart σ x) = _root_.Geometry.Toric.A2.chart σ x := rfl

theorem nativeYEquiv_deck (μ : _root_.Geometry.Toric.A2.L) (y : _root_.Geometry.Toric.A2.Y) : nativeYEquiv (_root_.Geometry.Toric.A2.deck μ y) = _root_.Center.Native.ToricCap.deckAct (μ 0,μ 1) (nativeYEquiv y) := by
  induction y using Quotient.inductionOn with
  | h p => rfl

theorem nativeYEquiv_height (y : _root_.Geometry.Toric.A2.Y) : _root_.Center.Native.ToricCap.height (nativeYEquiv y) = _root_.Geometry.Toric.A2.height y := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    show ToricCap.height (ToricCap.chart σ x) = _root_.Geometry.Toric.A2.height
      (_root_.Geometry.Toric.A2.chart σ x)
    rw [height_chart, _root_.Geometry.Toric.A2.height_chart, Fin.prod_univ_three]

theorem nativeYEquiv_zeroRays (y : _root_.Geometry.Toric.A2.Y) : _root_.Center.Native.CuspFibre.zeroRaySet (nativeYEquiv y) = _root_.Geometry.Toric.A2.zeroRaySet y := by
  induction y using Quotient.inductionOn with
  | h p => rfl

/-! ### The tubes and the caps -/

/-- The identification of the tubes. -/
def toNativeTube (y : _root_.Geometry.Toric.A2.Tube) : Tube :=
  ⟨nativeYEquiv y.1, by
    show ‖ToricCap.height (nativeYEquiv y.1)‖ < 1
    rw [nativeYEquiv_height]
    exact y.2⟩

/-- The inverse identification of the tubes. -/
def ofNativeTube (y : Tube) : _root_.Geometry.Toric.A2.Tube :=
  ⟨nativeYEquiv.symm y.1, by
    rw [← nativeYEquiv_height, Homeomorph.apply_symm_apply]
    exact y.2⟩

theorem ofNativeTube_toNativeTube (y : _root_.Geometry.Toric.A2.Tube) :
    ofNativeTube (toNativeTube y) = y :=
  Subtype.ext (nativeYEquiv.symm_apply_apply y.1)

theorem toNativeTube_ofNativeTube (y : Tube) : toNativeTube (ofNativeTube y) = y :=
  Subtype.ext (nativeYEquiv.apply_symm_apply y.1)

theorem continuous_toNativeTube : Continuous toNativeTube :=
  (nativeYEquiv.continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_ofNativeTube : Continuous ofNativeTube :=
  (nativeYEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The deck group element of a lattice translation. -/
def toDeck (μ : _root_.Geometry.Toric.A2.L) : Deck := Multiplicative.ofAdd (μ 0, μ 1)

/-- The lattice translation of a deck group element. -/
def ofDeck (g : Deck) : _root_.Geometry.Toric.A2.L := ![g.toAdd.1, g.toAdd.2]

theorem toDeck_ofDeck (g : Deck) : toDeck (ofDeck g) = g := by
  simp [toDeck, ofDeck]

theorem ofDeck_toDeck (μ : _root_.Geometry.Toric.A2.L) : ofDeck (toDeck μ) = μ := by
  ext i
  fin_cases i <;> simp [toDeck, ofDeck]

theorem toNativeTube_deck (μ : _root_.Geometry.Toric.A2.L) (y : _root_.Geometry.Toric.A2.Tube) :
    toNativeTube ⟨_root_.Geometry.Toric.A2.deck μ y.1,
      by rw [_root_.Geometry.Toric.A2.height_deck_apply]; exact y.2⟩ = toDeck μ • toNativeTube y :=
  Subtype.ext (nativeYEquiv_deck μ y.1)

theorem capRel_iff_orbitRel (y z : _root_.Geometry.Toric.A2.Tube) :
    _root_.Geometry.Toric.A2.capRel y z ↔
      MulAction.orbitRel Deck Tube (toNativeTube y) (toNativeTube z) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨μ, h⟩
    refine ⟨toDeck (-μ), ?_⟩
    rw [← toNativeTube_deck (-μ) z]
    congr 1
    refine Subtype.ext ?_
    show _root_.Geometry.Toric.A2.deck (-μ) z.1 = y.1
    rw [← h, _root_.Geometry.Toric.A2.deck_deck, neg_add_cancel,
      _root_.Geometry.Toric.A2.deck_zero_apply]
  · rintro ⟨g, h⟩
    refine ⟨-ofDeck g, ?_⟩
    have h' := congrArg ofNativeTube h
    rw [ofNativeTube_toNativeTube, ← toDeck_ofDeck g, ← toNativeTube_deck (ofDeck g) z,
      ofNativeTube_toNativeTube] at h'
    have h'' : _root_.Geometry.Toric.A2.deck (ofDeck g) z.1 = y.1 := congrArg Subtype.val h'
    rw [← h'', _root_.Geometry.Toric.A2.deck_deck, neg_add_cancel,
      _root_.Geometry.Toric.A2.deck_zero_apply]

/-- The native cap is the model cap. -/
def nativeCapEquiv : _root_.Geometry.Toric.A2.Cap ≃ₜ _root_.Center.Native.ToricCap.Cap where
  toFun := Quotient.map' toNativeTube fun y z h => (capRel_iff_orbitRel y z).mp h
  invFun := Quotient.map' ofNativeTube fun y z h => by
    rw [← toNativeTube_ofNativeTube y, ← toNativeTube_ofNativeTube z] at h
    exact (capRel_iff_orbitRel _ _).mpr h
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h y =>
      show _root_.Geometry.Toric.A2.capMk (ofNativeTube (toNativeTube y)) =
        _root_.Geometry.Toric.A2.capMk y
      rw [ofNativeTube_toNativeTube]
  right_inv p := by
    induction p using Quotient.inductionOn with
    | h y =>
      show ToricCap.capMk (toNativeTube (ofNativeTube y)) = ToricCap.capMk y
      rw [toNativeTube_ofNativeTube]
  continuous_toFun := Continuous.quotient_map' continuous_toNativeTube _
  continuous_invFun := Continuous.quotient_map' continuous_ofNativeTube _

theorem nativeCapEquiv_capMk (y : _root_.Geometry.Toric.A2.Tube) :
    nativeCapEquiv (_root_.Geometry.Toric.A2.capMk y) = ToricCap.capMk (toNativeTube y) := rfl

theorem nativeCapEquiv_q (p : _root_.Geometry.Toric.A2.Cap) : _root_.Center.Native.ToricCap.capHeight (nativeCapEquiv p) = _root_.Geometry.Toric.A2.q p := by
  induction p using Quotient.inductionOn with
  | h y =>
    show ToricCap.height (nativeYEquiv y.1) = _root_.Geometry.Toric.A2.height y.1
    exact nativeYEquiv_height y.1

theorem nativeCapEquiv_mk (p : _root_.Geometry.Toric.A2.Tube) : ∃ h, nativeCapEquiv (_root_.Geometry.Toric.A2.capMk p) = _root_.Center.Native.ToricCap.capMk ⟨nativeYEquiv p.1,h⟩ :=
  ⟨(toNativeTube p).2, rfl⟩

/-! ### The model hypotheses -/

theorem nativeModelHypotheses : _root_.Geometry.Toric.A2.ModelHypotheses where
  hausdorff := nativeYEquiv.symm.t2Space
  charts σ := by
    have h : _root_.Geometry.Toric.A2.chart σ = nativeYEquiv.symm ∘ ToricCap.chart σ := by
      funext x
      rfl
    rw [h]
    exact nativeYEquiv.symm.isOpenEmbedding.comp (chart_isOpenEmbedding σ)
  deck_zero := Homeomorph.ext _root_.Geometry.Toric.A2.deck_zero_apply
  deck_add := _root_.Geometry.Toric.A2.deck_deck
  height_deck := _root_.Geometry.Toric.A2.height_deck_apply
  free μ x hx h := by
    have h' : deckAct (μ 0, μ 1) (nativeYEquiv x) = nativeYEquiv x := by
      rw [← nativeYEquiv_deck, h]
    have hx' : ‖ToricCap.height (nativeYEquiv x)‖ < 1 := by
      rw [nativeYEquiv_height]
      exact hx
    have h0 := deckAct_eq_self_imp hx' h'
    ext i
    fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  proper K hK := by
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Deck)
      (hK.image continuous_toNativeTube) (hK.image continuous_toNativeTube)
    refine (hfin.preimage (f := toDeck) (fun μ _ ν _ h => ?_)).subset ?_
    · rw [← ofDeck_toDeck μ, ← ofDeck_toDeck ν, h]
    · rintro μ ⟨x, hx, y, hy, hxy⟩
      refine ⟨toNativeTube y, ⟨toNativeTube x, ⟨x, hx, rfl⟩, ?_⟩, ⟨y, hy, rfl⟩⟩
      show toDeck μ • toNativeTube x = toNativeTube y
      rw [← toNativeTube_deck μ x]
      exact congrArg toNativeTube (Subtype.ext hxy)
  compact_inner := by
    have h : {x : _root_.Geometry.Toric.A2.Cap | ‖_root_.Geometry.Toric.A2.q x‖ ≤ 1/2} =
        nativeCapEquiv ⁻¹' {p : Cap | ‖capHeight p‖ ≤ 1/2} := by
      ext x
      simp [nativeCapEquiv_q]
    rw [h, nativeCapEquiv.isCompact_preimage]
    exact isCompact_innerCap
  compact_representatives p hp := by
    have hp' : nativeCapEquiv p ∈ {p : Cap | ‖capHeight p‖ ≤ 1 / 2} := by
      show ‖capHeight (nativeCapEquiv p)‖ ≤ 1 / 2
      rw [nativeCapEquiv_q]
      exact hp
    rw [innerCap_eq_innerCore] at hp'
    obtain ⟨y, hy, hyp⟩ := hp'
    simp only [baseCones, mem_preimage, mem_iUnion, mem_insert_iff, mem_singleton_iff,
      exists_prop] at hy
    obtain ⟨σ, hσ, x, hx, hyx⟩ := hy
    have hb : ∃ b : Bool, σ = (0, 0, b) := by
      rcases hσ with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨b, rfl⟩ := hb
    have hy1 : ‖_root_.Geometry.Toric.A2.height (_root_.Geometry.Toric.A2.chart (0,0,b) x)‖ < 1 := by
      rw [← nativeYEquiv_height, nativeYEquiv_chart, hyx]
      exact y.2
    refine ⟨b, x, hy1, hx.1, ?_⟩
    apply nativeCapEquiv.injective
    rw [nativeCapEquiv_capMk, ← hyp]
    congr 1
    exact Subtype.ext hyx

/-! ### The central fibre and the divisor -/

/-- The native central fibre is the model central fibre. -/
def nativeFibreEquiv : _root_.Geometry.Toric.A2.W ≃ₜ _root_.Center.Native.CuspFibre.W :=
  nativeCapEquiv.subtype fun p => by
    show _root_.Geometry.Toric.A2.q p = 0 ↔ capHeight (nativeCapEquiv p) = 0
    rw [nativeCapEquiv_q]

theorem nativeFibreEquiv_val (w : _root_.Geometry.Toric.A2.W) : (nativeFibreEquiv w).1 = nativeCapEquiv w.1 := rfl

/-- The native divisor of the ray `(0,0,1)` is the model divisor. -/
def nativeDivisorEquiv : _root_.Geometry.Toric.A2.S ≃ₜ _root_.Center.Native.CuspFibre.Divisor :=
  nativeYEquiv.subtype fun y => by
    show ![0,0,1] ∈ _root_.Geometry.Toric.A2.zeroRaySet y ↔ originRay ∈ zeroRaySet (nativeYEquiv y)
    rw [nativeYEquiv_zeroRays]
    rfl

theorem nativeDivisorEquiv_val (s : _root_.Geometry.Toric.A2.S) : (nativeDivisorEquiv s).1 = nativeYEquiv s.1 := rfl

/-! ### The native marking -/

theorem native_log_exponent (z : Fin 4 → ℝ) (s r : ℝ) :
  _root_.Center.Native.ToricCap.logParam (z,s,r) =
    ![-(_root_.Center.Native.ToricCap.logHeight s r)*(z 1)+2*Real.pi*(z 2)*Complex.I,
      (_root_.Center.Native.ToricCap.logHeight s r)*(z 0)+2*Real.pi*(z 3)*Complex.I,
      _root_.Center.Native.ToricCap.logHeight s r] := by
  ext k
  fin_cases k
  · show 2 * Real.pi * z 2 * Complex.I - z 1 * logHeight s r =
      -(logHeight s r)*(z 1)+2*Real.pi*(z 2)*Complex.I
    ring
  · show 2 * Real.pi * z 3 * Complex.I + z 0 * logHeight s r =
      (logHeight s r)*(z 0)+2*Real.pi*(z 3)*Complex.I
    ring
  · rfl

/-- A model torus point is the native torus point of the same coordinates. -/
theorem toNative_torusPoint (u : Fin 3 → ℂ) (hu : ∀ i, u i ≠ 0) :
    nativeYEquiv (_root_.Geometry.Toric.A2.torusPoint u hu) = torusMk u := by
  show ToricCap.chart (0,0,true) (_root_.Geometry.Toric.A2.torusCoordinates u) =
    ToricCap.chart baseCone fun i => monomial u (dual baseCone i)
  congr 1
  funext i
  fin_cases i <;> simp [_root_.Geometry.Toric.A2.torusCoordinates, monomial, dual, baseCone,
    Fin.prod_univ_three, div_eq_mul_inv, mul_comm, mul_assoc]

/-- The model sector coordinates are the native parametrisation. -/
theorem sectorCoordinates_eq_param {r : ℝ} (hr : 0 < r) (s : ℝ) (w : Fin 4 → ℝ) :
    _root_.Geometry.Toric.A2.sectorCoordinates r s w = param (w, s, r) := by
  funext k
  fin_cases k
  · show Complex.exp _ = Complex.exp (2 * Real.pi * w 2 * Complex.I - w 1 * logHeight s r)
    congr 1
    simp only [logHeight]
    ring
  · show Complex.exp _ = Complex.exp (2 * Real.pi * w 3 * Complex.I + w 0 * logHeight s r)
    congr 1
    simp only [logHeight]
    ring
  · show (r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I) = Complex.exp (logHeight s r)
    rw [logHeight, _root_.Geometry.Toric.A2.exp_log_add hr]

theorem native_marking (r : _root_.Center.Native.Collar) (s : ℝ) (z : Fin 4 → ℝ) :
  letI := nativeModelHypotheses
  nativeCapEquiv (_root_.Geometry.Toric.A2.sectorMark r r.2 s (PeriodTorusHigherHomology.coordinateProjection 4
    (z + _root_.Center.Native.ToricCap.isotopy s))) =
    _root_.Center.Native.ToricCap.collarLift z s r := by
  have inst : _root_.Geometry.Toric.A2.ModelHypotheses := nativeModelHypotheses
  have hr : 0 < (r:ℝ) ∧ (r:ℝ) < 1 := r.2
  show nativeCapEquiv (_root_.Geometry.Toric.A2.sectorMark r hr s
    (PeriodTorusHigherHomology.coordinateProjection 4 (z + isotopy s))) = collarLift z s r
  rw [_root_.Geometry.Toric.A2.sectorMark_coordinateProjection]
  show ToricCap.capMk (toNativeTube _) = ToricCap.capMk (collarTube z s r)
  congr 1
  refine Subtype.ext ?_
  show nativeYEquiv (_root_.Geometry.Toric.A2.torusPoint
    (_root_.Geometry.Toric.A2.sectorCoordinates r s (z + isotopy s))
    (_root_.Geometry.Toric.A2.sectorCoordinates_ne_zero hr.1 s (z + isotopy s))) =
    torusMk (affineParam (z, s, r.1))
  rw [toNative_torusPoint, affineParam, sectorCoordinates_eq_param r.2.1]


/-! ### The local topology of the native fibre and tubes -/

theorem native_local_topology :
  MetrizableSpace _root_.Center.Native.CuspFibre.W ∧ LocallyContractibleSpace _root_.Center.Native.CuspFibre.W ∧
  ∀ ε : ℝ, MetrizableSpace {p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖ < ε} ∧
    LocallyContractibleSpace {p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖ < ε} := by
  have := nativeModelHypotheses
  refine ⟨nativeFibreEquiv.symm.isEmbedding.metrizableSpace,
    _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph nativeFibreEquiv
      _root_.Geometry.Toric.A2.fibre_locallyContractible, fun ε => ?_⟩
  let e : _root_.Geometry.Toric.A2.TubeAt ε ≃ₜ {p : Cap // ‖capHeight p‖ < ε} :=
    nativeCapEquiv.subtype fun p => by rw [nativeCapEquiv_q]
  exact ⟨e.symm.isEmbedding.metrizableSpace,
    _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph e
      (_root_.Geometry.Toric.A2.tube_locallyContractible ε)⟩


/-! ### The native Clemens retraction -/

def nativeRetraction : _root_.Geometry.Toric.A2.CompatibleRetraction
  (⟨fun x => ‖_root_.Center.Native.ToricCap.capHeight x‖,_root_.Center.Native.ToricCap.continuous_capHeight.norm⟩ : C(_root_.Center.Native.ToricCap.Cap,ℝ)) :=
  letI := nativeModelHypotheses
  _root_.Geometry.Toric.A2.clemensRetraction.transport nativeCapEquiv _ fun p => by
    show ‖capHeight (nativeCapEquiv p)‖ = ‖_root_.Geometry.Toric.A2.q p‖
    rw [nativeCapEquiv_q]

theorem nativeRetraction_transport (s : unitInterval) (p : _root_.Geometry.Toric.A2.Cap) :
  letI := nativeModelHypotheses
  nativeRetraction.homotopy (s,nativeCapEquiv p) = nativeCapEquiv (_root_.Geometry.Toric.A2.clemensRetraction.homotopy (s,p)) :=
  _root_.Geometry.Toric.A2.CompatibleRetraction.transport_homotopy _ nativeCapEquiv _ _ s p


/-! ### The compactified base -/

open UpperHalfPlane

def nativeEnd (ε : ℝ) : Set _root_.Center.Native.BaseOrbifold :=
  _root_.Center.Native.baseCuspEnd (1/2) (by norm_num) ''
    {x : _root_.Center.Native.Circle₁ × _root_.Center.Native.Collar | (x.2:ℝ)<ε}

def nativeClosedEnd (ε : ℝ) : Set _root_.Center.Native.BaseOrbifold :=
  _root_.Center.Native.baseCuspEnd (1/2) (by norm_num) ''
    {x : _root_.Center.Native.Circle₁ × _root_.Center.Native.Collar | (x.2:ℝ)≤ε}

/-- A point of the deep horoball is a cusp-end point of small depth. -/
theorem exists_baseCuspEnd_of_mem_horoball {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) {z : ℍ}
    (hz : 1 / (2 * ε) ≤ (cuspCoord z).im) :
    ∃ x : Circle₁ × Collar, (x.2 : ℝ) = (1/2) / (cuspCoord z).im ∧
      baseCuspEnd (1/2) (by norm_num) x = baseMk z := by
  have hz' : z ∈ horoball (1/2) := by
    rw [mem_horoball_iff]
    refine lt_of_lt_of_le ?_ hz
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  refine ⟨(((horoBaseCoord (1/2) (by norm_num) ⟨z, hz'⟩).1 : Circle₁),
    (horoBaseCoord (1/2) (by norm_num) ⟨z, hz'⟩).2), rfl, ?_⟩
  rw [baseCuspEnd_coe]
  congr 1
  have := (horoBaseCoord (1/2) (by norm_num)).symm_apply_apply ⟨z, hz'⟩
  exact congrArg Subtype.val this

theorem mem_nativeEnd_iff {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) (b : BaseOrbifold) :
    b ∈ nativeEnd ε ↔ ∃ z ∈ horoball (1 / (2 * ε)), baseMk z = b := by
  constructor
  · rintro ⟨⟨s, t⟩, ht, rfl⟩
    induction s using QuotientAddGroup.induction_on with
    | H s =>
      refine ⟨horoPoint (1/2) (by norm_num) s t, ?_, (baseCuspEnd_coe _ _ s t)⟩
      rw [mem_horoball_iff, im_cuspCoord_horoPoint, div_div]
      have ht' : (t : ℝ) < ε := ht
      exact one_div_lt_one_div_of_lt (by linarith [t.2.1]) (by linarith)
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := exists_baseCuspEnd_of_mem_horoball hε (le_of_lt hz)
    refine ⟨x, ?_, hxz⟩
    show (x.2 : ℝ) < ε
    rw [hx]
    rw [mem_horoball_iff] at hz
    have him : 0 < (cuspCoord z).im := im_pos _
    rw [div_lt_iff₀ him]
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2 * ε)] at hz
    linarith

theorem mem_nativeClosedEnd_iff {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) (b : BaseOrbifold) :
    b ∈ nativeClosedEnd ε ↔ ∃ z ∈ closedHoroball (1 / (2 * ε)), baseMk z = b := by
  constructor
  · rintro ⟨⟨s, t⟩, ht, rfl⟩
    induction s using QuotientAddGroup.induction_on with
    | H s =>
      refine ⟨horoPoint (1/2) (by norm_num) s t, ?_, (baseCuspEnd_coe _ _ s t)⟩
      rw [mem_closedHoroball_iff, im_cuspCoord_horoPoint, div_div]
      have ht' : (t : ℝ) ≤ ε := ht
      exact one_div_le_one_div_of_le (by linarith [t.2.1]) (by linarith)
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedHoroball_iff] at hz
    obtain ⟨x, hx, hxz⟩ := exists_baseCuspEnd_of_mem_horoball hε hz
    refine ⟨x, ?_, hxz⟩
    show (x.2 : ℝ) ≤ ε
    have him : 0 < (cuspCoord z).im := im_pos _
    rw [hx, div_le_iff₀ him]
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * ε)] at hz
    linarith

/-- The saturation of a `Γ`-invariant image. -/
theorem baseMk_preimage_image (S : Set ℍ) :
    baseMk ⁻¹' (baseMk '' S) = ⋃ γ ∈ (Set.univ : Set Γ), baseAction γ ⁻¹' S := by
  ext w
  simp only [mem_preimage, mem_image, mem_iUnion, mem_univ, exists_true_left]
  constructor
  · rintro ⟨z, hz, hzw⟩
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hzw)
    refine ⟨g, ?_⟩
    have hg' : g • w = z := hg
    show g • w ∈ S
    rw [hg']
    exact hz
  · rintro ⟨g, hg⟩
    exact ⟨baseAction g w, hg, baseMk_smul g w⟩

theorem isClosed_nativeClosedEnd {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) : IsClosed (nativeClosedEnd ε) := by
  have h4 : (0 : ℝ) < 4 * ε := by linarith
  have hR : (0 : ℝ) < 1 / (4 * ε) := div_pos one_pos h4
  have hP : HoroballPreciselyInvariant (1 / (4 * ε)) := by
    refine horoballPreciselyInvariant ?_
    rw [le_div_iff₀ h4]
    linarith
  have h2R : (2 * (1 / (4 * ε)) : ℝ) = 1 / (2 * ε) := by
    field_simp
    ring
  have heq : nativeClosedEnd ε = baseMk '' closedHoroball (2 * (1 / (4 * ε))) := by
    ext b
    rw [mem_nativeClosedEnd_iff hε, h2R]
    rfl
  rw [heq]
  have hq : IsQuotientMap baseMk := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isClosed_preimage, baseMk_preimage_image]
  exact isClosed_iUnion_preimage_closedHoroball hR hP Set.univ

theorem isOpen_nativeEnd (ε : ℝ) : IsOpen (nativeEnd ε) :=
  isOpenMap_baseCuspEnd (1/2) (by norm_num) _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem isCompact_compl_nativeEnd {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) : IsCompact (nativeEnd ε)ᶜ := by
  have h4 : (0 : ℝ) < 4 * ε := by linarith
  have hR : (1 : ℝ) / 2 ≤ 1 / (4 * ε) := one_div_le_one_div_of_le h4 (by linarith)
  have h2R : (2 * (1 / (4 * ε)) : ℝ) = 1 / (2 * ε) := by
    field_simp
    ring
  have h6 : (0 : ℝ) < 1 / (6 * (1 / (4 * ε))) := div_pos one_pos (by positivity)
  refine ((isCompact_coreTile h6).image
    continuous_baseMk).of_isClosed_subset (isOpen_nativeEnd ε).isClosed_compl ?_
  intro b hb
  induction b using Quotient.inductionOn with
  | h z =>
    obtain ⟨g, hg⟩ := exists_baseAction_mem_closedTile z
    refine ⟨baseAction g z, ⟨hg, ?_⟩, baseMk_smul g z⟩
    by_contra hlt
    rw [not_le] at hlt
    refine hb ?_
    rw [mem_nativeEnd_iff hε]
    rcases mem_horoball_of_im_lt hR hg hlt with h | h
    · rw [h2R] at h
      exact ⟨baseAction g z, h, baseMk_smul g z⟩
    · rw [h2R] at h
      refine ⟨baseAction (a₂ ^ 3) (baseAction g z), h, ?_⟩
      show baseMk ((a₂ ^ 3) • (g • z)) = baseMk z
      rw [baseMk_smul, baseMk_smul]

theorem native_base_inputs :
  LocallyCompactSpace _root_.Center.Native.BaseOrbifold ∧ T2Space _root_.Center.Native.BaseOrbifold ∧
  IsOpenEmbedding (_root_.Center.Native.baseCuspEnd (1/2) (by norm_num)) ∧
  (∀ ε : ℝ, 0<ε → ε≤1/2 → IsCompact (nativeEnd ε)ᶜ ∧ IsClosed (nativeClosedEnd ε)) ∧
  (⋂ ε : {ε : ℝ // 0<ε ∧ ε≤1/2}, nativeClosedEnd ε.1) = ∅ := by
  have hemb : IsOpenEmbedding (baseCuspEnd (1/2) (by norm_num)) :=
    baseCuspEnd_isOpenEmbedding (by norm_num) (horoballPreciselyInvariant le_rfl)
  refine ⟨baseOrbifoldHomeomorphPlane.locallyCompactSpace_iff.mpr inferInstance,
    baseOrbifoldHomeomorphPlane.symm.t2Space, hemb,
    fun ε h1 h2 => ⟨isCompact_compl_nativeEnd ⟨h1, h2⟩, isClosed_nativeClosedEnd ⟨h1, h2⟩⟩, ?_⟩
  refine Set.eq_empty_of_forall_notMem fun b hb => ?_
  rw [mem_iInter] at hb
  obtain ⟨x, hx, hxb⟩ := hb ⟨1/2, by norm_num, le_rfl⟩
  have hpos : 0 < (x.2 : ℝ) / 2 := half_pos x.2.2.1
  obtain ⟨x', hx', hx'b⟩ := hb ⟨(x.2 : ℝ) / 2, hpos, by
    have := x.2.2.2
    linarith⟩
  have hxx' : x' = x := hemb.injective (hx'b.trans hxb.symm)
  have h1 : (x'.2 : ℝ) ≤ (x.2 : ℝ) / 2 := hx'
  rw [hxx'] at h1
  linarith [x.2.2.1]


/-! ### The open gluing -/

def nativeCuspSet (ε : ℝ) : Set _root_.Center.Native.CompactBase :=
  {_root_.Center.Native.cuspPoint} ∪ OnePoint.some '' nativeEnd ε

theorem coe_mem_nativeCuspSet_iff (ε : ℝ) (b : BaseOrbifold) :
    (b : CompactBase) ∈ nativeCuspSet ε ↔ b ∈ nativeEnd ε := by
  constructor
  · rintro (h | ⟨b', hb', hb⟩)
    · exact absurd (mem_singleton_iff.mp h) (OnePoint.coe_ne_infty b)
    · rw [OnePoint.coe_injective hb] at hb'
      exact hb'
  · intro h
    exact Or.inr ⟨b, h, rfl⟩

/-- A point of the open centre over the deep end of the base lies in the cusp end of `X°`. -/
theorem mem_range_cuspEnd_of_baseProjection_mem {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1/2) (o : OpenCenter)
    (ho : baseProjection o ∈ nativeEnd ε) : o ∈ Set.range (cuspEnd (1/2) (by norm_num)) := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective o
  change openCenterMk p ∈ _
  rw [mem_nativeEnd_iff hε] at ho
  obtain ⟨z, hz, hzp⟩ := ho
  have hzp' : baseMk z = baseMk p.1 := hzp
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hzp')
  obtain ⟨e, c, he⟩ := exists_deck_lift γ
  have hmem : openCenterMk (e • p) ∈ openCenterMk '' {p : Total 4 | p.1 ∈ horoball (2 * (1/2))} := by
    refine ⟨e • p, ?_, rfl⟩
    show (e • p).1 ∈ horoball (2 * (1/2))
    rw [paperData.deckGroup_smul_def, he.1 p]
    show baseAction γ p.1 ∈ horoball (2 * (1/2))
    have : baseAction γ p.1 = z := hγ
    rw [this, mem_horoball_iff]
    rw [mem_horoball_iff] at hz
    refine lt_of_le_of_lt ?_ hz
    rw [show (2 * (1/2) : ℝ) = 1 by norm_num, le_div_iff₀ (by linarith : (0:ℝ) < 2 * ε)]
    linarith
  rw [← cuspEnd_image_inner (1/2) (by norm_num)] at hmem
  have hsm : openCenterMk (e • p) = openCenterMk p := paperData.openCenterMk_smul e p
  rw [hsm] at hmem
  exact Set.image_subset_range _ _ hmem

theorem native_gluing_inputs (ℓ : ℤ) :
  IsOpenEmbedding (_root_.Center.Native.toricCuspCap.capInclusion ℓ) ∧
  (∀ ε : ℝ, 0<ε → ε<1/2 → ∀ x : _root_.Center.Native.ToricClosed ℓ,
    _root_.Center.Native.toricProjection ℓ x ∈ nativeCuspSet ε →
    x∈Set.range (_root_.Center.Native.toricCuspCap.capInclusion ℓ)) ∧
  (∀ ε : ℝ, 0<ε → ε<1/2 → ∀ p : _root_.Center.Native.ToricCap.Cap,
    _root_.Center.Native.toricProjection ℓ (_root_.Center.Native.toricCuspCap.capInclusion ℓ p) ∈ nativeCuspSet ε ↔
    ‖_root_.Center.Native.ToricCap.capHeight p‖<ε) := by
  refine ⟨Glue.isOpenEmbedding_inr toricCuspCap.cuspEnd_isOpenEmbedding
    (toricCuspCap.shearedCollar_isOpenEmbedding ℓ), ?_, ?_⟩
  · intro ε hε hε' x hx
    rcases Glue.exists_rep x with ⟨o, rfl⟩ | ⟨y, -, rfl⟩
    · have hx' : baseProjection o ∈ nativeEnd ε := by
        rw [← coe_mem_nativeCuspSet_iff]
        exact hx
      obtain ⟨q, hq⟩ := mem_range_cuspEnd_of_baseProjection_mem ⟨hε, le_of_lt hε'⟩ o hx'
      refine ⟨toricCuspCap.collar (cuspShear (-ℓ) q.1, q.2), ?_⟩
      rw [← toricCuspCap.inclusion_cuspEnd ℓ q]
      show toricCuspCap.inclusion ℓ (cuspEnd (1/2) (by norm_num) q) = _
      rw [hq]
      rfl
    · exact ⟨y, rfl⟩
  · intro ε hε hε' p
    show capProjection (1/2) (by norm_num) p ∈ nativeCuspSet ε ↔ ‖capHeight p‖ < ε
    by_cases h : capHeight p = 0
    · rw [capProjection_of_eq _ h, h, norm_zero]
      exact ⟨fun _ => hε, fun _ => Or.inl rfl⟩
    · rw [capProjection_of_ne _ h, coe_mem_nativeCuspSet_iff]
      constructor
      · rintro ⟨x, hx, hxp⟩
        have hemb := baseCuspEnd_injective (by norm_num : (0:ℝ) < 1/2)
          (horoballPreciselyInvariant le_rfl)
        have := hemb hxp
        rw [← depth_val h]
        have hx2 : (x.2 : ℝ) < ε := hx
        have : x.2 = depth p := congrArg Prod.snd this
        rw [← this]
        exact hx2
      · intro hp
        refine ⟨(angle (capHeight p), depth p), ?_, rfl⟩
        show (depth p : ℝ) < ε
        rw [depth_val h]
        exact hp


/-! ### The literal preimages of the cusp sets -/

theorem isOpen_nativeCuspSet {ε : ℝ} (hε : 0<ε ∧ ε<1/2) : IsOpen (nativeCuspSet ε) := by
  rw [OnePoint.isOpen_iff_of_mem (Or.inl rfl)]
  have hpre : (OnePoint.some ⁻¹' nativeCuspSet ε : Set BaseOrbifold) = nativeEnd ε := by
    ext b
    exact coe_mem_nativeCuspSet_iff ε b
  rw [hpre]
  exact ⟨(isOpen_nativeEnd ε).isClosed_compl, isCompact_compl_nativeEnd ⟨hε.1, le_of_lt hε.2⟩⟩

def nativeCuspOpen (ε : ℝ) (hε : 0<ε ∧ ε<1/2) : Opens _root_.Center.Native.CompactBaseCat :=
  ⟨nativeCuspSet ε, isOpen_nativeCuspSet hε⟩

def nativeTubeHomeo (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
  {p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖<ε} ≃ₜ
  ((Opens.map (_root_.Center.Native.toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen ε hε)) :=
  _root_.Geometry.Toric.A2.completePreimageHomeo
    ⟨toricCuspCap.inclusion ℓ, toricCuspCap.continuous_inclusion ℓ⟩
    ⟨toricCuspCap.capInclusion ℓ, toricCuspCap.continuous_capInclusion ℓ⟩
    (toricCuspCap.projectionHom ℓ).hom (nativeCuspSet ε) {p | ‖capHeight p‖ < ε}
    (native_gluing_inputs ℓ).1
    (fun x => by
      rcases Glue.exists_rep x with ⟨o, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨o, rfl⟩
      · exact Or.inr ⟨y, rfl⟩)
    (fun c => (native_gluing_inputs ℓ).2.2 ε hε.1 hε.2 c)
    (fun o ho => (native_gluing_inputs ℓ).2.1 ε hε.1 hε.2 _ ho)

theorem nativeTubeHomeo_val (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2)
  (p : {p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖<ε}) :
  (nativeTubeHomeo ℓ ε hε p).1 = _root_.Center.Native.toricCuspCap.capInclusion ℓ p.1 := rfl

theorem nativeTubeHomeo_local_topology (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
  MetrizableSpace ((Opens.map (_root_.Center.Native.toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen ε hε)) ∧
  LocallyContractibleSpace ((Opens.map (_root_.Center.Native.toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen ε hε)) := by
  have h := (native_local_topology.2.2 ε)
  have := h.1
  exact ⟨(nativeTubeHomeo ℓ ε hε).symm.isEmbedding.metrizableSpace,
    _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph (nativeTubeHomeo ℓ ε hε) h.2⟩

theorem nativeTubeHomeo_fibre_square (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) (w : _root_.Center.Native.CuspFibre.W) :
  (nativeTubeHomeo ℓ ε hε ⟨w.1,by rw [w.2,norm_zero]; exact hε.1⟩).1 =
    (_root_.Center.Native.CuspFibre.projectionFibreHomeo ℓ w).1 := rfl

end Center.Native.CuspFibre
