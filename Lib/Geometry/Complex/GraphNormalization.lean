/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane

/-!
# Holomorphic graph normalization

For a splitting `E = U × W` of complex vector spaces and a linear map `Z : U → W`, the
quotient map `Π_Z = [Z, 1] : U × W → W` (`quotientMap`) has kernel the graph of `-Z`
(`kernelPlane`, the image of the column frame `graphFrame Z = (1, -Z)`), and its dual map has
image the row plane `rowPlane Z` in the dual space. Projection to `U` identifies the kernel plane
with `U` (`kernelProjection`), and restriction to `W` identifies the row plane with the dual of
`W` (`rowRestriction`).
-/

noncomputable section
universe u v w w' h s t
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

namespace HolomorphicGraph

section N01
variable {U : Type u} {W : Type v}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The normalized quotient map `Π_Z = [Z, 1] : U × W → W`, `(u, w) ↦ Z u + w`. -/
def quotientMap (Z : U →ₗ[ℂ] W) : (U × W) →ₗ[ℂ] W := Z.coprod LinearMap.id

/-- The normalized column frame `G_Z = (1, -Z) : U → U × W`, `u ↦ (u, -Z u)`. -/
def graphFrame (Z : U →ₗ[ℂ] W) : U →ₗ[ℂ] (U × W) := LinearMap.id.prod (-Z)

/-- The kernel plane `P_Z = ker Π_Z ⊆ U × W`. -/
def kernelPlane (Z : U →ₗ[ℂ] W) : Submodule ℂ (U × W) := (quotientMap Z).ker

/-- The row plane `L_Z = im Π_Z^* ⊆ (U × W)^*`, the functionals factoring through `Π_Z`. -/
def rowPlane (Z : U →ₗ[ℂ] W) : Submodule ℂ (Module.Dual ℂ (U × W)) :=
  (quotientMap Z).dualMap.range

theorem quotientMap_apply (Z : U →ₗ[ℂ] W) (u : U) (w : W) :
    quotientMap Z (u,w) = Z u + w := rfl

theorem graphFrame_apply (Z : U →ₗ[ℂ] W) (u : U) :
    graphFrame Z u = (u,-Z u) := rfl

private theorem mem_kernelPlane_iff (Z : U →ₗ[ℂ] W) (x : U × W) :
    x ∈ kernelPlane Z ↔ x.2 = -Z x.1 := by
  rw [kernelPlane, LinearMap.mem_ker, eq_neg_iff_add_eq_zero, add_comm]
  rfl

/-- The kernel plane is the graph of `-Z`. -/
theorem kernelPlane_eq_graph [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W) :
    kernelPlane Z = (-Z).graph := by
  ext x
  rw [mem_kernelPlane_iff, LinearMap.mem_graph_iff, LinearMap.neg_apply]

/-- The kernel plane is the image of the column frame. -/
theorem kernelPlane_eq_range [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W) :
    kernelPlane Z = (graphFrame Z).range := by
  ext x
  rw [mem_kernelPlane_iff, LinearMap.mem_range]
  constructor
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩
  · rintro ⟨y, rfl⟩
    rfl

/-- Projection to `U` identifies the kernel plane with `U`; its inverse is the column frame. -/
def kernelProjection (Z : U →ₗ[ℂ] W) : kernelPlane Z ≃ₗ[ℂ] U where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨graphFrame Z y, (mem_kernelPlane_iff Z _).2 rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((mem_kernelPlane_iff Z x.val).1 x.2).symm)
  right_inv _ := rfl

theorem kernelProjection_apply [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W)
    (x : kernelPlane Z) :
    kernelProjection Z x = x.val.1 := rfl

private theorem quotientMap_comp_inr (Z : U →ₗ[ℂ] W) :
    (quotientMap Z).comp (LinearMap.inr ℂ U W) = LinearMap.id := by
  ext w
  simp [quotientMap]

/-- Restriction to `W` identifies the row plane with the dual of `W`; its inverse is the dual
map of the quotient map. -/
def rowRestriction (Z : U →ₗ[ℂ] W) : rowPlane Z ≃ₗ[ℂ] Module.Dual ℂ W where
  toFun ell := ell.val.comp (LinearMap.inr ℂ U W)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨(quotientMap Z).dualMap φ, LinearMap.mem_range_self _ φ⟩
  left_inv ell := by
    rcases ell with ⟨_, φ, rfl⟩
    apply Subtype.ext
    ext x <;> simp [quotientMap]
  right_inv φ := by
    simp only [LinearMap.dualMap_apply', LinearMap.comp_assoc, quotientMap_comp_inr,
      LinearMap.comp_id]

theorem rowRestriction_apply [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W)
    (ell : rowPlane Z) (w : W) :
    rowRestriction Z ell w = ell.val (0,w) := rfl

/-- The kernel plane has the dimension of `U` and the row plane that of `W`. -/
theorem plane_finranks [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (Z : U →ₗ[ℂ] W) :
    Module.finrank ℂ (kernelPlane Z) = Module.finrank ℂ U ∧
    Module.finrank ℂ (rowPlane Z) = Module.finrank ℂ W :=
  ⟨(kernelProjection Z).finrank_eq,
    (rowRestriction Z).finrank_eq.trans (Subspace.dual_finrank_eq)⟩

end N01

end HolomorphicGraph
