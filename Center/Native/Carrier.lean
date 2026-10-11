/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Lib.Algebra.Homology.ThreeColumnPage
import Lib.Algebra.Homology.ThreeColumnPage.LowerDifferentials
import Lib.AlgebraicTopology.SingularHomology.MayerVietoris.SingularHomology
import Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere
import Center.Native.EulerClass

/-!
# The carrier interface of the center and the four worlds

The circuit `W4 → W3 → W2 → W1 → W2 → W3 → W4` of the paper's Theorem 1.1 consumes a fixed
list of receipts from the center family `X_ℓ`.  This module states that list as a structure,
`Center.Carrier`, so that the center becomes a replaceable node: the old analytic threefold of
`Hopf/Proof/LCP` (through the `W4W1` development) and the native center of
`Center/Native/` both instantiate it, and the circuit is proved once from the structure.

The receipts (every one a statement about the carrier, none about how it was built):

* a family of topological spaces `Space ℓ`, `ℓ ∈ ℤ`, the member `Space 0` a compact
  Hausdorff second-countable smooth manifold modelled on a real six-dimensional space;
* `π₁`: `Space 0` is simply connected, and a simply connected member has `ℓ = 0` (the
  residual character of the paper's Prop. 4.2, in the form the circuit uses);
* integral homology of `Space 0`: `H_k = 0` for `0 < k < 6` and `H₆ ≅ ℤ` (the paper's
  Prop. 4.12 inputs);
* a three-column page `page` with the lower-transfer condition (the paper's Lemma 4.11; the
  page is the Leray page of the zero member, as inherited from `W4W1`).

The four worlds are restated here on the native arithmetic data of `Center.Native.EulerClass`
(`W4`, `W3`) and on an arbitrary carrier and page (`W2`, `W1`), exactly as in
`W4W1/Worlds.lean`; the bridge `W4W1/CenterNativeBridge.lean` shows the two spellings agree.

The circuit theorem for an arbitrary carrier is `W4W1/CarrierCircuit.lean`: its `W2 → W1`
edge uses the smooth six-dimensional recognition theorem of `Hopf/Proof/Recognition.lean`,
which `Center` cannot import.
-/

open scoped Manifold ContDiff

universe v

namespace Center.Native

/-- The standard unit six-sphere in seven-dimensional Euclidean space. -/
abbrev SixSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

/-- W4: the absolute value of the denominator-cleared Hamiltonian charge is one. -/
def W4 (ℓ₀ : ℤ) : Prop := (p ℓ₀).natAbs = 1

/-- W3: the residual relation matrix is unimodular over the integers. -/
def W3 (ℓ₀ : ℤ) : Prop := IsUnit (R ℓ₀)

/-- W2: simple connectivity together with the three lower integral Leray-map assertions on a
three-column page. -/
def W2 (X : Type) [TopologicalSpace X] (P : ThreeColumnPage.Data.{0, v} ℤ) : Prop :=
  SimplyConnectedSpace X ∧ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero P

/-- W1: the carrier is homeomorphic to the standard topological six-sphere. -/
def W1 (X : Type) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ SixSphere)

theorem w4_to_w3 (ℓ₀ : ℤ) : W4 ℓ₀ → W3 ℓ₀ := by
  intro h
  exact (R_isUnit_iff ℓ₀).mpr ((p_natAbs_eq_one_iff ℓ₀).mp h)

theorem w3_to_w4 (ℓ₀ : ℤ) : W3 ℓ₀ → W4 ℓ₀ := by
  intro h
  exact (p_natAbs_eq_one_iff ℓ₀).mpr ((R_isUnit_iff ℓ₀).mp h)

theorem w4_iff (ℓ₀ : ℤ) : W4 ℓ₀ ↔ ℓ₀ = 0 := p_natAbs_eq_one_iff ℓ₀

theorem w3_iff (ℓ₀ : ℤ) : W3 ℓ₀ ↔ ℓ₀ = 0 := R_isUnit_iff ℓ₀

end Center.Native

namespace Center

open Center.Native

/-- The receipts of a center family consumed by the world circuit.  See the module docstring.
The universe parameter is that of the page's entries. -/
structure Carrier where
  /-- The family of closed centers `X_ℓ`. -/
  Space : ℤ → Type
  /-- Each member is a topological space. -/
  [topologicalSpace : ∀ ℓ, TopologicalSpace (Space ℓ)]
  /-- The real model space of the smooth structure on the zero member. -/
  Model : Type
  [normedAddCommGroup : NormedAddCommGroup Model]
  [normedSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  /-- The zero member is six-dimensional. -/
  finrank_model : Module.finrank ℝ Model = 6
  [chartedSpace : ChartedSpace Model (Space 0)]
  [isManifold : IsManifold 𝓘(ℝ, Model) ∞ (Space 0)]
  [t2Space : T2Space (Space 0)]
  [compactSpace : CompactSpace (Space 0)]
  [secondCountableTopology : SecondCountableTopology (Space 0)]
  /-- The zero member is simply connected (the paper's Prop. 4.2 at `ℓ₀ = 0`). -/
  simplyConnected_zero : SimplyConnectedSpace (Space 0)
  /-- A simply connected member has zero framing (the residual character of Prop. 4.2). -/
  ell_eq_zero_of_simplyConnected : ∀ ℓ, SimplyConnectedSpace (Space ℓ) → ℓ = 0
  /-- Integral homology of the zero member vanishes in degrees one to five. -/
  homology_subsingleton :
    ∀ k, 0 < k → k < 6 → Subsingleton (SingularMayerVietoris.SingularHomology (Space 0) k)
  /-- Integral homology of the zero member in degree six is `ℤ`. -/
  homologySixEquiv : SingularMayerVietoris.SingularHomology (Space 0) 6 ≃ₗ[ℤ] ℤ
  /-- The three-column lower page of the zero member. -/
  page : ThreeColumnPage.Data.{0, v} ℤ
  /-- The lower-transfer condition on that page (the paper's Lemma 4.11, in the form the
  circuit uses). -/
  lowerTransfer : ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero page

attribute [instance] Carrier.topologicalSpace Carrier.normedAddCommGroup Carrier.normedSpace
  Carrier.finiteDimensional Carrier.chartedSpace Carrier.isManifold Carrier.t2Space
  Carrier.compactSpace Carrier.secondCountableTopology

namespace Carrier

variable (C : Carrier.{v})

/-- The reverse middle edge: a `W1` homeomorphism supplies simple connectivity; the lower
transfer is a receipt. -/
theorem w1_to_w2 (ℓ : ℤ) : W1 (C.Space ℓ) → W2 (C.Space ℓ) C.page := by
  intro h
  refine ⟨?_, C.lowerTransfer⟩
  let _ : SimplyConnectedSpace SixSphere := EuclideanSphere.simplyConnectedSpace 4
  exact h.some.toHomotopyEquiv.simplyConnectedSpace

/-- `W2 → W3`: simple connectivity forces zero framing, where the matrix is unimodular. -/
theorem w2_to_w3 (ℓ : ℤ) : W2 (C.Space ℓ) C.page → W3 ℓ := by
  intro h
  exact (w3_iff ℓ).mpr (C.ell_eq_zero_of_simplyConnected ℓ h.1)

/-- `W3 → W2`: unimodularity forces zero framing, where the zero member is simply connected;
the lower transfer is a receipt. -/
theorem w3_to_w2 (ℓ : ℤ) : W3 ℓ → W2 (C.Space ℓ) C.page := by
  intro h
  obtain rfl : ℓ = 0 := (w3_iff ℓ).mp h
  exact ⟨C.simplyConnected_zero, C.lowerTransfer⟩

end Carrier

end Center
