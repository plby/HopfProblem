/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Divisor
import Center.Native.ToricCap.Collar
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

end Center.Native.CuspFibre
