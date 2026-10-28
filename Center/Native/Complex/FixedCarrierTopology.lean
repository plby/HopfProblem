/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData

/-!
# The fixed closed carrier: topology and the literal projection

The zero member `X₀ = X° ∪ N₀` of the native closed center is a nonempty compact connected
Hausdorff second-countable space, covered by the two open embeddings of the open center `X°` and
of the toric cap `N₀`. A point of `X°` and a point of `N₀` agree in `X₀` exactly when they are the
cusp end and the sheared collar of one point `q` of `MT(g₀) × (0,1)`. The literal projection to the
compactified base restricts to the base projection on `X°` and to the cap projection on `N₀`. The
sheared collar is onto the complement of the central fibre `{t = 0}` of the cap, and the cap
height has modulus the collar coordinate.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native

/-- The complex model `ℂ³` of the analytic structures on the closed carrier. -/
abbrev E₃ := EuclideanSpace ℂ (Fin 3)

/-- The topology of the fixed carrier `X₀`, its two open parameterizations, their exact mixed
equality, the two literal projection equations, and the image and height of the sheared
collar. -/
theorem native_topology_projection :
    Nonempty (closedCenter.Space 0) ∧ CompactSpace (closedCenter.Space 0) ∧
    ConnectedSpace (closedCenter.Space 0) ∧ T2Space (closedCenter.Space 0) ∧
    SecondCountableTopology (closedCenter.Space 0) ∧
    IsOpenEmbedding (toricCuspCap.inclusion 0) ∧ IsOpenEmbedding (toricCuspCap.capInclusion 0) ∧
    range (toricCuspCap.inclusion 0) ∪ range (toricCuspCap.capInclusion 0) = univ ∧
    (∀ o n, toricCuspCap.inclusion 0 o=toricCuspCap.capInclusion 0 n ↔
      ∃ q, toricCuspCap.cuspEnd q=o ∧ toricCuspCap.shearedCollar 0 q=n) ∧
    (∀ o, toricProjection 0 (toricCuspCap.inclusion 0 o)=(baseProjection o : CompactBase)) ∧
    (∀ n, toricProjection 0 (toricCuspCap.capInclusion 0 n)=toricCuspCap.capProjection n) ∧
    range (toricCuspCap.shearedCollar 0)={n | ToricCap.capHeight n ≠ 0} ∧
    ∀ q, ‖ToricCap.capHeight (toricCuspCap.shearedCollar 0 q)‖=(q.2 : ℝ) := by
  have he := toricCuspCap.cuspEnd_isOpenEmbedding
  have hf := toricCuspCap.shearedCollar_isOpenEmbedding 0
  have hconn : ConnectedSpace (closedCenter.Space 0) := by
    have := toric_simplyConnectedSpace_zero
    change ConnectedSpace (ToricClosed 0)
    infer_instance
  refine ⟨⟨toricCuspCap.inclusion 0 (Classical.arbitrary _)⟩, inferInstance,
    hconn, inferInstance, inferInstance, toricCuspCap.inclusion_isOpenEmbedding 0,
    Glue.isOpenEmbedding_inr he hf, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · intro o n
    exact ComplexManifold.glue_inl_eq_inr_iff he.injective hf.injective o n
  · have hr : range (toricCuspCap.shearedCollar 0) = range toricCuspCap.collar := by
      simpa [image_univ] using toricCuspCap.shearedCollar_image_setOf 0 (fun _ => True)
    rw [hr]
    ext n
    constructor
    · rintro ⟨q, rfl⟩
      exact ToricCap.capHeight_collar_ne_zero q
    · exact fun hn => ToricCap.exists_collar_eq hn
  · intro q
    exact ToricCap.norm_capHeight_collar _

end Center.Native.Complex.FixedCarrier

end
