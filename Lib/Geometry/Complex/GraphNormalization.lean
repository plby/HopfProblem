/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane
import Lib.Geometry.Complex.PeriodPlane.Graph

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

section N02
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {U : Type u} {W : Type v} {E : Type w}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup E] [Module ℂ E]

/-- A family of vectors `f : S → E` is holomorphic on `O` when every linear functional of `f`
is holomorphic there. -/
def HolVec (f : S → E) (O : Set S) : Prop :=
  ∀ ell : Module.Dual ℂ E, ContMDiffOn 𝓘(ℂ,H) 𝓘(ℂ,ℂ) 1 (fun s => ell (f s)) O

/-- A family of linear maps is holomorphic on `O` when its value on every vector is. -/
def HolLinear (f : S → U →ₗ[ℂ] W) (O : Set S) : Prop :=
  ∀ u : U, HolVec (H := H) (fun s => f s u) O

/-- A family of subspaces is a holomorphic rank-`n` subbundle when it has local holomorphic
injective frames `ℂⁿ → E`. -/
def HolPlane (P : S → Submodule ℂ E) (n : ℕ) : Prop :=
  ∀ s : S, ∃ O : TopologicalSpace.Opens S, s ∈ O ∧
    ∃ A : S → (Fin n → ℂ) →ₗ[ℂ] E,
      HolLinear (H := H) A O ∧
      ∀ t ∈ O, Function.Injective (A t) ∧ (A t).range = P t

private abbrev CHol (c : S → ℂ) (O : Set S) : Prop := ContMDiffOn 𝓘(ℂ,H) 𝓘(ℂ,ℂ) 1 c O

private theorem holVec_const (v : E) (O : Set S) : HolVec (H := H) (fun _ : S => v) O :=
  fun _ => contMDiffOn_const

private theorem HolVec.add {f g : S → E} {O : Set S} (hf : HolVec (H := H) f O)
    (hg : HolVec (H := H) g O) : HolVec (H := H) (fun s => f s + g s) O := fun ell => by
  simp only [map_add]; exact (hf ell).add (hg ell)

private theorem HolVec.neg {f : S → E} {O : Set S} (hf : HolVec (H := H) f O) :
    HolVec (H := H) (fun s => -f s) O := fun ell => by
  simp only [map_neg]; exact (hf ell).neg

private theorem HolVec.smul {c : S → ℂ} {f : S → E} {O : Set S} (hc : CHol (H := H) c O)
    (hf : HolVec (H := H) f O) : HolVec (H := H) (fun s => c s • f s) O := fun ell => by
  simp only [map_smul, smul_eq_mul]; exact hc.mul (hf ell)

private theorem HolVec.sum {ι : Type*} (t : Finset ι) {f : ι → S → E} {O : Set S}
    (hf : ∀ i ∈ t, HolVec (H := H) (f i) O) : HolVec (H := H) (fun s => ∑ i ∈ t, f i s) O :=
  fun ell => by
    simpa only [map_sum] using contMDiffOn_finsetSum fun i hi => hf i hi ell

private theorem HolVec.map {F : Type*} [AddCommGroup F] [Module ℂ F] {f : S → E} {O : Set S}
    (hf : HolVec (H := H) f O) (L : E →ₗ[ℂ] F) : HolVec (H := H) (fun s => L (f s)) O :=
  fun ell => hf (ell.comp L)

private theorem HolVec.mono {f : S → E} {O O' : Set S} (hf : HolVec (H := H) f O)
    (h : O' ⊆ O) : HolVec (H := H) f O' := fun ell => (hf ell).mono h

private theorem HolVec.congr {f g : S → E} {O : Set S} (hf : HolVec (H := H) f O)
    (h : ∀ s ∈ O, g s = f s) : HolVec (H := H) g O := fun ell =>
  (hf ell).congr fun s hs => by rw [h s hs]

private theorem holVec_of_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) {f : S → E}
    {O : Set S} (hf : ∀ i, CHol (H := H) (fun s => b.repr (f s) i) O) :
    HolVec (H := H) f O := by
  have : HolVec (H := H) (fun s => ∑ i ∈ Finset.univ, b.repr (f s) i • b i) O :=
    HolVec.sum _ fun i _ => HolVec.smul (hf i) (holVec_const _ _)
  exact this.congr fun s _ => (b.sum_repr (f s)).symm

private theorem HolVec.coord {ι : Type*} (b : Module.Basis ι ℂ E) {f : S → E} {O : Set S}
    (hf : HolVec (H := H) f O) (i : ι) : CHol (H := H) (fun s => b.repr (f s) i) O :=
  hf (b.coord i)

/-- A holomorphic vector family is holomorphic on every open set around each of its points: the
global property is local. -/
private theorem holVec_of_local {f : S → E}
    (h : ∀ s, ∃ O : TopologicalSpace.Opens S, s ∈ O ∧ HolVec (H := H) f O) :
    HolVec (H := H) f Set.univ := fun ell => by
  refine contMDiffOn_univ.2 fun s => ?_
  obtain ⟨O, hs, hO⟩ := h s
  exact (hO ell).contMDiffAt (O.isOpen.mem_nhds hs)

private theorem HolLinear.apply [FiniteDimensional ℂ U] {F : S → U →ₗ[ℂ] W} {v : S → U}
    {O : Set S} (hF : HolLinear (H := H) F O) (hv : HolVec (H := H) v O) :
    HolVec (H := H) (fun s => F s (v s)) O := by
  let b := Module.finBasis ℂ U
  have : HolVec (H := H) (fun s => ∑ i ∈ Finset.univ, b.repr (v s) i • F s (b i)) O :=
    HolVec.sum _ fun i _ => HolVec.smul (hv.coord b i) (hF (b i))
  refine this.congr fun s _ => ?_
  conv_lhs => rw [← b.sum_repr (v s)]
  simp only [map_sum, map_smul]

private theorem HolLinear.comp {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    [FiniteDimensional ℂ U] {F : S → U →ₗ[ℂ] W} {G : S → U' →ₗ[ℂ] U} {O : Set S}
    (hF : HolLinear (H := H) F O) (hG : HolLinear (H := H) G O) :
    HolLinear (H := H) (fun s => (F s).comp (G s)) O := fun u => hF.apply (hG u)

private theorem HolLinear.mono {F : S → U →ₗ[ℂ] W} {O O' : Set S}
    (hF : HolLinear (H := H) F O) (h : O' ⊆ O) : HolLinear (H := H) F O' :=
  fun u => (hF u).mono h

private theorem HolLinear.congr {F G : S → U →ₗ[ℂ] W} {O : Set S}
    (hF : HolLinear (H := H) F O) (h : ∀ s ∈ O, G s = F s) : HolLinear (H := H) G O :=
  fun u => (hF u).congr fun s hs => by rw [h s hs]

private theorem holLinear_const (F : U →ₗ[ℂ] W) (O : Set S) :
    HolLinear (H := H) (fun _ : S => F) O := fun _ => holVec_const _ _

private theorem holLinear_of_local {F : S → U →ₗ[ℂ] W}
    (h : ∀ s, ∃ O : TopologicalSpace.Opens S, s ∈ O ∧ HolLinear (H := H) F O) :
    HolLinear (H := H) F Set.univ := fun u =>
  holVec_of_local fun s => let ⟨O, hs, hO⟩ := h s; ⟨O, hs, hO u⟩

/-- The determinant of a matrix family with holomorphic entries is holomorphic. -/
private theorem cHol_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : S → Matrix ι ι ℂ}
    {O : Set S} (hM : ∀ i j, CHol (H := H) (fun s => M s i j) O) :
    CHol (H := H) (fun s => (M s).det) O := by
  simp only [Matrix.det_apply]
  refine contMDiffOn_finsetSum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ => hM _ _)

/-- Cramer's rule: the inverse of an invertible matrix family with holomorphic entries has
holomorphic entries. -/
private theorem cHol_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : S → Matrix ι ι ℂ}
    {O : Set S} (hM : ∀ i j, CHol (H := H) (fun s => M s i j) O)
    (hd : ∀ s ∈ O, (M s).det ≠ 0) (i j : ι) :
    CHol (H := H) (fun s => (M s)⁻¹ i j) O := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (ContMDiffOn.inv₀ (cHol_det hM) hd).mul (cHol_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contMDiffOn_const
  · exact hM k l

/-- A family of linear maps is holomorphic exactly when its matrix entries in fixed bases are. -/
private theorem holLinear_of_toMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bU : Module.Basis ι ℂ U) (bW : Module.Basis κ ℂ W) {F : S → U →ₗ[ℂ] W} {O : Set S}
    (hF : ∀ i j, CHol (H := H) (fun s => LinearMap.toMatrix bU bW (F s) i j) O) :
    HolLinear (H := H) F O := by
  intro u
  refine holVec_of_coord bW fun i => ?_
  have : CHol (H := H)
      (fun s => ∑ j, LinearMap.toMatrix bU bW (F s) i j * bU.repr u j) O :=
    contMDiffOn_finsetSum fun j _ => (hF i j).mul contMDiffOn_const
  refine this.congr fun s _ => ?_
  rw [← LinearMap.toMatrix_mulVec_repr bU bW (F s) u]
  rfl

private theorem HolLinear.toMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bU : Module.Basis ι ℂ U) (bW : Module.Basis κ ℂ W) {F : S → U →ₗ[ℂ] W} {O : Set S}
    (hF : HolLinear (H := H) F O) (i : κ) (j : ι) :
    CHol (H := H) (fun s => LinearMap.toMatrix bU bW (F s) i j) O := by
  simpa only [LinearMap.toMatrix_apply] using (hF (bU j)).coord bW i

/-- The pointwise inverse of a holomorphic family of invertible linear maps is holomorphic. -/
private theorem HolLinear.inverse {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ U']
    {F : S → U →ₗ[ℂ] U'} {G : S → U' →ₗ[ℂ] U} {O : Set S} (hF : HolLinear (H := H) F O)
    (hd : Module.finrank ℂ U = Module.finrank ℂ U')
    (hG : ∀ s ∈ O, (G s).comp (F s) = LinearMap.id) : HolLinear (H := H) G O := by
  let bU := Module.finBasis ℂ U
  let bU' := Module.finBasisOfFinrankEq ℂ U' hd.symm
  let M : S → Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ :=
    fun s => LinearMap.toMatrix bU bU' (F s)
  have hinv : ∀ s ∈ O, LinearMap.toMatrix bU' bU (G s) = (M s)⁻¹ := by
    intro s hs
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← LinearMap.toMatrix_comp, hG s hs, LinearMap.toMatrix_id]
  have hdet : ∀ s ∈ O, (M s).det ≠ 0 := by
    intro s hs h0
    have h1 : LinearMap.toMatrix bU' bU (G s) * M s = 1 := by
      rw [← LinearMap.toMatrix_comp, hG s hs, LinearMap.toMatrix_id]
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine holLinear_of_toMatrix bU' bU fun i j => ?_
  exact (cHol_inv (fun k l => hF.toMatrix bU bU' k l) hdet i j).congr fun s hs => by
    rw [hinv s hs]

private theorem HolLinear.neg {F : S → U →ₗ[ℂ] W} {O : Set S} (hF : HolLinear (H := H) F O) :
    HolLinear (H := H) (fun s => -F s) O := fun u => (hF u).neg

private theorem kernelPlane_inj {Z Z' : U →ₗ[ℂ] W} (h : kernelPlane Z = kernelPlane Z') :
    Z = Z' := by
  ext u
  have hm : (u, -Z u) ∈ kernelPlane Z' := h ▸ (mem_kernelPlane_iff Z _).2 rfl
  simpa using ((mem_kernelPlane_iff Z' _).1 hm)

/-- A subspace of the dimension of `U` meeting `W` only in `0` is a kernel plane. -/
private theorem exists_kernelPlane [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (P : Submodule ℂ (U × W)) (hd : Module.finrank ℂ P = Module.finrank ℂ U)
    (ht : Disjoint P (LinearMap.inr ℂ U W).range) : ∃ Z : U →ₗ[ℂ] W, P = kernelPlane Z := by
  let f : P →ₗ[ℂ] U := (LinearMap.fst ℂ U W).comp P.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (x : U × W) ∈ (LinearMap.inr ℂ U W).range :=
      ⟨(x : U × W).2, Prod.ext hx.symm rfl⟩
    exact Subtype.ext ((Submodule.disjoint_def.1 ht) _ x.2 hx')
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩
  let e := LinearEquiv.ofBijective f hbij
  refine ⟨-((LinearMap.snd ℂ U W).comp (P.subtype.comp e.symm.toLinearMap)), ?_⟩
  ext x
  rw [mem_kernelPlane_iff]
  simp only [LinearMap.neg_apply, neg_neg, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.subtype_apply, LinearMap.snd_apply]
  constructor
  · intro hx
    have : e.symm x.1 = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    rw [this]
  · intro hx
    have h1 : ((e.symm x.1 : P) : U × W).1 = x.1 := e.apply_symm_apply x.1
    have : x = (e.symm x.1 : P) := Prod.ext h1.symm hx
    rw [this]
    exact (e.symm x.1).2

/-- On a set where a holomorphic injective frame spans the kernel planes of `Z`, the family `Z`
is holomorphic: `Z = -D C⁻¹` for the frame `(C, D)`. -/
private theorem holLinear_of_frame [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {Z : S → U →ₗ[ℂ] W} {O : Set S}
    {A : S → (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] (U × W)} (hA : HolLinear (H := H) A O)
    (hfr : ∀ t ∈ O, Function.Injective (A t) ∧ (A t).range = kernelPlane (Z t)) :
    HolLinear (H := H) Z O := by
  classical
  let C : S → (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] U := fun t => (LinearMap.fst ℂ U W).comp (A t)
  let D : S → (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] W := fun t => (LinearMap.snd ℂ U W).comp (A t)
  have hCb : ∀ t ∈ O, Function.Bijective (C t) := by
    intro t ht'
    obtain ⟨hinj, hr⟩ := hfr t ht'
    have hi : Function.Injective (C t) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hmem : A t v ∈ kernelPlane (Z t) := hr ▸ LinearMap.mem_range_self _ v
      have h2 := (mem_kernelPlane_iff _ _).1 hmem
      have h1 : (A t v).1 = 0 := hv
      rw [h1, map_zero, neg_zero] at h2
      exact hinj ((Prod.ext h1 h2).trans (map_zero _).symm)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_fin_fun ℂ)).1 hi⟩
  let G : S → U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) := fun t =>
    if hb : Function.Bijective (C t) then (LinearEquiv.ofBijective _ hb).symm.toLinearMap else 0
  have hG : ∀ t ∈ O, (G t).comp (C t) = LinearMap.id := by
    intro t ht'
    refine LinearMap.ext fun v => ?_
    simp only [G, dif_pos (hCb t ht'), LinearMap.comp_apply]
    exact (LinearEquiv.ofBijective _ (hCb t ht')).symm_apply_apply v
  have hCG : ∀ t ∈ O, ∀ u, C t (G t u) = u := by
    intro t ht' u
    simp only [G, dif_pos (hCb t ht'), LinearEquiv.coe_coe]
    exact (LinearEquiv.ofBijective _ (hCb t ht')).apply_symm_apply u
  have hC : HolLinear (H := H) C O := fun v => (hA v).map (LinearMap.fst ℂ U W)
  have hD : HolLinear (H := H) D O := fun v => (hA v).map (LinearMap.snd ℂ U W)
  have hGhol : HolLinear (H := H) G O :=
    hC.inverse (Module.finrank_fin_fun ℂ) hG
  refine (hD.comp hGhol).neg.congr fun t ht' => ?_
  ext u
  have hmem : A t (G t u) ∈ kernelPlane (Z t) :=
    (hfr t ht').2 ▸ LinearMap.mem_range_self _ _
  have h2 := (mem_kernelPlane_iff _ _).1 hmem
  have h1 : (A t (G t u)).1 = u := hCG t ht' u
  rw [h1] at h2
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, D, LinearMap.snd_apply, h2, neg_neg]

/-- Unique holomorphic normalization of a holomorphic rank-`dim U` subbundle transverse to `W`:
it is the family of kernel planes of a unique holomorphic `Z : S → Hom(U, W)`. -/
theorem column_normalization [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (P : S → Submodule ℂ (U × W))
    (hP : HolPlane (H := H) P (Module.finrank ℂ U))
    (ht : ∀ s, Disjoint (P s) (LinearMap.inr ℂ U W).range) :
    ∃! Z : S → U →ₗ[ℂ] W,
      HolLinear (H := H) Z Set.univ ∧ ∀ s, P s = kernelPlane (Z s) := by
  classical
  set n := Module.finrank ℂ U
  have hdim : ∀ s, Module.finrank ℂ (P s) = n := by
    intro s
    obtain ⟨O, hs, A, -, hfr⟩ := hP s
    obtain ⟨hinj, hr⟩ := hfr s hs
    rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  choose Z hZ using fun s => exists_kernelPlane (P s) (hdim s) (ht s)
  refine ⟨Z, ⟨holLinear_of_local fun s => ?_, hZ⟩, fun Z' hZ' =>
    funext fun s => kernelPlane_inj ((hZ'.2 s).symm.trans (hZ s))⟩
  obtain ⟨O, hs, A, hA, hfr⟩ := hP s
  exact ⟨O, hs, holLinear_of_frame hA fun t ht' => ⟨(hfr t ht').1, (hfr t ht').2.trans (hZ t)⟩⟩

/-- A column frame `(C, D)` of a kernel plane with invertible `C` gives `Z = -D C⁻¹`. -/
theorem column_frame_formula [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W) (C : U ≃ₗ[ℂ] U) (D : U →ₗ[ℂ] W)
    (h : (C.toLinearMap.prod D).range = kernelPlane Z) :
    Z = -D.comp C.symm.toLinearMap := by
  ext u
  have hm : (C.toLinearMap.prod D) (C.symm u) ∈ kernelPlane Z :=
    h ▸ LinearMap.mem_range_self _ _
  have h2 : D (C.symm u) = -Z u := by simpa using (mem_kernelPlane_iff _ _).1 hm
  rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, neg_neg]

/-- The kernel planes of a holomorphic family of linear maps form a holomorphic subbundle of the
dimension of `U`. -/
theorem holomorphic_kernel [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (Z : S → U →ₗ[ℂ] W) (hZ : HolLinear (H := H) Z Set.univ) :
    HolPlane (H := H) (fun s => kernelPlane (Z s)) (Module.finrank ℂ U) := by
  let e := (Module.finBasis ℂ U).equivFun.symm
  intro s
  refine ⟨⊤, trivial, fun t => (graphFrame (Z t)).comp e.toLinearMap, ?_, fun t _ => ⟨?_, ?_⟩⟩
  · intro v
    rw [TopologicalSpace.Opens.coe_top]
    have : HolVec (H := H)
        (fun t => LinearMap.inl ℂ U W (e v) + LinearMap.inr ℂ U W (-Z t (e v))) Set.univ :=
      (holVec_const _ _).add ((hZ (e v)).neg.map _)
    refine this.congr fun t _ => ?_
    simp [graphFrame]
  · intro v v' hv
    have := congrArg Prod.fst hv
    exact e.injective this
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
    exact (kernelPlane_eq_range _).symm

/-- In finite dimension `HolVec` is the holomorphy of the vector-valued map. -/
theorem holVec_iff_c2HolOn [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] {V₀ : Type w'} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
    [FiniteDimensional ℂ V₀] (f : S → V₀) (O : Set S) :
    HolVec (H := H) f O ↔ ComplexGeometry.HolOn (inferInstance : ChartedSpace H S)
      (inferInstance : ChartedSpace V₀ V₀) f O := by
  unfold ComplexGeometry.HolOn
  constructor
  · intro hf
    let b := Module.finBasis ℂ V₀
    let e := b.equivFun.toContinuousLinearEquiv
    have he : ContMDiffOn 𝓘(ℂ,H) 𝓘(ℂ,Fin (Module.finrank ℂ V₀) → ℂ) 1 (fun s => e (f s)) O :=
      contMDiffOn_pi_space.2 fun i => hf (b.coord i)
    have := (e.symm : (Fin (Module.finrank ℂ V₀) → ℂ) →L[ℂ] V₀).contMDiff.comp_contMDiffOn he
    refine this.congr fun s _ => ?_
    simp
  · intro hf ell
    exact (LinearMap.toContinuousLinearMap ell).contMDiff.comp_contMDiffOn hf

end N02

section N03
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {U : Type u} {W : Type v}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
private theorem mem_rowPlane_iff (Z : U →ₗ[ℂ] W) (ell : Module.Dual ℂ (U × W)) :
    ell ∈ rowPlane Z ↔ ell = (quotientMap Z).dualMap (ell.comp (LinearMap.inr ℂ U W)) := by
  constructor
  · rintro ⟨φ, rfl⟩
    congr 1
    ext w
    simp [quotientMap]
  · intro h
    exact h ▸ LinearMap.mem_range_self _ _

omit [FiniteDimensional ℂ U] in
private theorem rowPlane_inj {Z Z' : U →ₗ[ℂ] W} (h : rowPlane Z = rowPlane Z') : Z = Z' := by
  ext u
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hm : (quotientMap Z).dualMap φ ∈ rowPlane Z' := h ▸ LinearMap.mem_range_self _ _
  have := congrArg (fun ell : Module.Dual ℂ (U × W) => ell (u, 0)) ((mem_rowPlane_iff _ _).1 hm)
  simp [quotientMap] at this
  rw [map_sub, this, sub_self]

/-- A subspace of the dual whose restriction to `W` is an isomorphism is a row plane. -/
private theorem exists_rowPlane (L : Submodule ℂ (Module.Dual ℂ (U × W)))
    (hb : Function.Bijective (fun ell : L => ell.val.comp (LinearMap.inr ℂ U W))) :
    ∃ Z : U →ₗ[ℂ] W, L = rowPlane Z := by
  let r : L →ₗ[ℂ] Module.Dual ℂ W := (LinearMap.inr ℂ U W).dualMap.comp L.subtype
  have hr : Function.Bijective r := hb
  let e := LinearEquiv.ofBijective r hr
  let K : Module.Dual ℂ W →ₗ[ℂ] Module.Dual ℂ U :=
    (LinearMap.inl ℂ U W).dualMap.comp (L.subtype.comp e.symm.toLinearMap)
  let Z : U →ₗ[ℂ] W :=
    (Module.evalEquiv ℂ W).symm.toLinearMap.comp (K.dualMap.comp (Module.Dual.eval ℂ U))
  have hZ : ∀ φ u, φ (Z u) = (e.symm φ : Module.Dual ℂ (U × W)) (u, 0) := by
    intro φ u
    simp [Z, K]
  refine ⟨Z, Submodule.eq_of_le_of_finrank_eq (fun ell hell => ?_) ?_⟩
  · have he : e.symm (r ⟨ell, hell⟩) = ⟨ell, hell⟩ := e.symm_apply_apply _
    refine (mem_rowPlane_iff Z ell).2 (LinearMap.ext fun x => ?_)
    have key : ∀ u, ell (0, Z u) = ell (u, 0) := by
      intro u
      have := hZ (ell.comp (LinearMap.inr ℂ U W)) u
      rw [show e.symm (ell.comp (LinearMap.inr ℂ U W)) = ⟨ell, hell⟩ from he] at this
      simpa using this
    obtain ⟨u, w⟩ := x
    have h1 : ((u, w) : U × W) = (u, 0) + (0, w) := by simp
    have h2 : ((0 : U), Z u + w) = (0, Z u) + (0, w) := by simp
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.inr_apply,
      quotientMap_apply]
    rw [h1, h2, map_add, map_add, key]
  · rw [(plane_finranks Z).2, ← Subspace.dual_finrank_eq (K := ℂ) (V := W),
      ← e.finrank_eq]

/-- Unique holomorphic normalization of a holomorphic rank-`dim W` subbundle of the dual whose
restriction to `W` is an isomorphism: it is the family of row planes of a unique holomorphic
`Z`. -/
theorem row_normalization [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (L : S → Submodule ℂ (Module.Dual ℂ (U × W)))
    (hL : HolPlane (H := H) L (Module.finrank ℂ W))
    (ht : ∀ s, Function.Bijective
      (fun ell : L s => ell.val.comp (LinearMap.inr ℂ U W))) :
    ∃! Z : S → U →ₗ[ℂ] W,
      HolLinear (H := H) Z Set.univ ∧ ∀ s, L s = rowPlane (Z s) := by
  classical
  set r := Module.finrank ℂ W
  choose Z hZ using fun s => exists_rowPlane (L s) (ht s)
  refine ⟨Z, ⟨holLinear_of_local fun s => ?_, hZ⟩, fun Z' hZ' => funext fun s => ?_⟩
  · obtain ⟨O, hs, B, hB, hfr⟩ := hL s
    refine ⟨O, hs, ?_⟩
    let R : S → (Fin r → ℂ) →ₗ[ℂ] Module.Dual ℂ W :=
      fun t => (LinearMap.inr ℂ U W).dualMap.comp (B t)
    have hRb : ∀ t ∈ O, Function.Bijective (R t) := by
      intro t ht'
      obtain ⟨hinj, hr⟩ := hfr t ht'
      have hi : Function.Injective (R t) := by
        intro v v' hv
        have hm : ∀ v, B t v ∈ L t := fun v => hr ▸ LinearMap.mem_range_self _ v
        have : (⟨B t v, hm v⟩ : L t) = ⟨B t v', hm v'⟩ := (ht t).1 hv
        exact hinj (congrArg Subtype.val this)
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((Module.finrank_fin_fun ℂ).trans Subspace.dual_finrank_eq.symm)).1 hi⟩
    let G : S → Module.Dual ℂ W →ₗ[ℂ] (Fin r → ℂ) := fun t =>
      if hb : Function.Bijective (R t) then (LinearEquiv.ofBijective _ hb).symm.toLinearMap
      else 0
    have hG : ∀ t ∈ O, (G t).comp (R t) = LinearMap.id := by
      intro t ht'
      refine LinearMap.ext fun v => ?_
      simp only [G, dif_pos (hRb t ht'), LinearMap.comp_apply]
      exact (LinearEquiv.ofBijective _ (hRb t ht')).symm_apply_apply v
    have hRG : ∀ t ∈ O, ∀ ψ, R t (G t ψ) = ψ := by
      intro t ht' ψ
      simp only [G, dif_pos (hRb t ht'), LinearEquiv.coe_coe]
      exact (LinearEquiv.ofBijective _ (hRb t ht')).apply_symm_apply ψ
    have hR : HolLinear (H := H) R O := fun v => (hB v).map (LinearMap.inr ℂ U W).dualMap
    have hGhol : HolLinear (H := H) G O :=
      hR.inverse ((Module.finrank_fin_fun ℂ).trans Subspace.dual_finrank_eq.symm) hG
    have hBG : HolLinear (H := H) (fun t => (B t).comp (G t)) O := hB.comp hGhol
    let bW := Module.finBasis ℂ W
    intro u
    refine holVec_of_coord bW fun j => ?_
    have h1 : CHol (H := H) (fun t => (B t) (G t (bW.dualBasis j)) (u, 0)) O :=
      hBG (bW.dualBasis j) (Module.Dual.eval ℂ (U × W) (u, 0))
    refine h1.congr fun t ht' => ?_
    have hmem : B t (G t (bW.dualBasis j)) ∈ rowPlane (Z t) :=
      hZ t ▸ (hfr t ht').2 ▸ LinearMap.mem_range_self _ _
    have hres : (B t (G t (bW.dualBasis j))).comp (LinearMap.inr ℂ U W) = bW.dualBasis j :=
      hRG t ht' _
    rw [(mem_rowPlane_iff _ _).1 hmem, hres]
    simp [quotientMap]
  · exact rowPlane_inj ((hZ'.2 s).symm.trans (hZ s))

/-- A row frame `[B₁, B₂]` of a row plane with invertible `B₂` gives `Z = B₂⁻¹ B₁`. -/
theorem row_frame_formula (Z : U →ₗ[ℂ] W) (B₁ : U →ₗ[ℂ] W) (B₂ : W ≃ₗ[ℂ] W)
    (h : (B₁.coprod B₂.toLinearMap).dualMap.range = rowPlane Z) :
    Z = B₂.symm.toLinearMap.comp B₁ := by
  ext u
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.eq_symm_apply, ← sub_eq_zero,
    ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hm : (B₁.coprod B₂.toLinearMap).dualMap φ ∈ rowPlane Z := h ▸ LinearMap.mem_range_self _ _
  have := congrArg (fun ell : Module.Dual ℂ (U × W) => ell (u, 0)) ((mem_rowPlane_iff _ _).1 hm)
  simp [quotientMap] at this
  rw [map_sub, this, sub_self]

/-- The row planes of a holomorphic family of linear maps form a holomorphic subbundle of the
dual of the dimension of `W`. -/
theorem holomorphic_row [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (Z : S → U →ₗ[ℂ] W) (hZ : HolLinear (H := H) Z Set.univ) :
    HolPlane (H := H) (fun s => rowPlane (Z s)) (Module.finrank ℂ W) := by
  let bU := Module.finBasis ℂ U
  let e := (Module.finBasis ℂ W).dualBasis.equivFun.symm
  intro s
  refine ⟨⊤, trivial, fun t => (quotientMap (Z t)).dualMap.comp e.toLinearMap, ?_,
    fun t _ => ⟨?_, ?_⟩⟩
  · intro v
    rw [TopologicalSpace.Opens.coe_top]
    have hd : HolVec (H := H) (fun t => (Z t).dualMap (e v)) Set.univ :=
      holVec_of_coord bU.dualBasis fun j => by
        simpa using (hZ (bU j)) (e v)
    have : HolVec (H := H) (fun t => (LinearMap.fst ℂ U W).dualMap ((Z t).dualMap (e v)) +
        (LinearMap.snd ℂ U W).dualMap (e v)) Set.univ :=
      (hd.map _).add (holVec_const _ _)
    refine this.congr fun t _ => ?_
    ext x <;> simp [quotientMap]
  · exact (LinearMap.dualMap_injective_of_surjective fun w => ⟨(0, w), by simp [quotientMap]⟩).comp
      e.injective
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)]
    rfl

theorem kernelPlane_injective : Function.Injective (kernelPlane : (U →ₗ[ℂ] W) → Submodule ℂ (U × W)) :=
  fun _ _ h => kernelPlane_inj h

theorem rowPlane_injective : Function.Injective (rowPlane : (U →ₗ[ℂ] W) → Submodule ℂ (Module.Dual ℂ (U × W))) :=
  fun _ _ h => rowPlane_inj h

end N03

section N04
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {U : Type u} {W : Type v} {F : Type w} {F' : Type w'}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] in
/-- For a holomorphic family of linear maps between spaces of equal dimension, the points where
it is bijective form an open set, on which the pointwise inverse is holomorphic. -/
private theorem HolLinear.local_inverse {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {L : S → V →ₗ[ℂ] V'} {O : Set S} (hL : HolLinear (H := H) L O) (hO : IsOpen O)
    (hd : Module.finrank ℂ V = Module.finrank ℂ V') :
    IsOpen (O ∩ {s | Function.Bijective (L s)}) ∧
    ∃ G : S → V' →ₗ[ℂ] V, HolLinear (H := H) G (O ∩ {s | Function.Bijective (L s)}) ∧
      ∀ s, Function.Bijective (L s) →
        (G s).comp (L s) = LinearMap.id ∧ (L s).comp (G s) = LinearMap.id := by
  classical
  let φ : V' ≃ₗ[ℂ] V := (LinearEquiv.ofFinrankEq _ _ hd).symm
  let b := Module.finBasis ℂ V
  have hbij : ∀ s, Function.Bijective (L s) ↔
      (LinearMap.toMatrix b b (φ.toLinearMap.comp (L s))).det ≠ 0 := by
    intro s
    rw [LinearMap.det_toMatrix, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      Module.End.isUnit_iff, LinearMap.coe_comp, LinearEquiv.coe_coe,
      EquivLike.comp_bijective]
  have hc : ContinuousOn (fun s => (LinearMap.toMatrix b b (φ.toLinearMap.comp (L s))).det) O :=
    (cHol_det fun i j => (HolLinear.comp (holLinear_const φ.toLinearMap O) hL).toMatrix b b i j).continuousOn
  refine ⟨?_, ?_⟩
  · have := hc.isOpen_inter_preimage hO (isOpen_compl_singleton (x := (0 : ℂ)))
    convert this using 2
    ext s
    exact hbij s
  · let G : S → V' →ₗ[ℂ] V := fun s =>
      if hb : Function.Bijective (L s) then (LinearEquiv.ofBijective _ hb).symm.toLinearMap
      else 0
    have hG : ∀ s, Function.Bijective (L s) →
        (G s).comp (L s) = LinearMap.id ∧ (L s).comp (G s) = LinearMap.id := by
      intro s hb
      refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
      · simp only [G, dif_pos hb, LinearMap.comp_apply]
        exact (LinearEquiv.ofBijective _ hb).symm_apply_apply v
      · simp only [G, dif_pos hb, LinearMap.comp_apply, LinearEquiv.coe_coe]
        exact (LinearEquiv.ofBijective _ hb).apply_symm_apply v
    exact ⟨G, (hL.mono Set.inter_subset_left).inverse hd fun s hs => (hG s hs.2).1, hG⟩

/-- Normalization of a holomorphic family of quotient maps whose restriction to `W` is an
isomorphism: `(Π|_W)⁻¹ Π = [Z, 1]` with the holomorphic `Z = (Π|_W)⁻¹ Π|_U`. -/
theorem quotient_normalization [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (piq : S → (U × W) →ₗ[ℂ] F)
    (hpiq : HolLinear (H := H) piq Set.univ)
    (e : S → W ≃ₗ[ℂ] F) (he : ∀ s w, e s w = piq s (0,w)) :
    HolLinear (H := H) (fun s => (e s).symm.toLinearMap.comp
      ((piq s).comp (LinearMap.inl ℂ U W))) Set.univ ∧
    ∀ s, (e s).symm.toLinearMap.comp (piq s) =
      quotientMap ((e s).symm.toLinearMap.comp ((piq s).comp (LinearMap.inl ℂ U W))) := by
  refine ⟨holLinear_of_local fun s => ⟨⊤, trivial, ?_⟩, fun s => ?_⟩
  · rw [TopologicalSpace.Opens.coe_top]
    have hinr : HolLinear (H := H) (fun t => (piq t).comp (LinearMap.inr ℂ U W)) Set.univ :=
      hpiq.comp (holLinear_const _ _)
    have hinv : HolLinear (H := H) (fun t => (e t).symm.toLinearMap) Set.univ :=
      hinr.inverse (e s).finrank_eq fun t _ => LinearMap.ext fun w => by
        simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
          LinearMap.id_apply, ← he]
        exact (e t).symm_apply_apply w
    exact hinv.comp (hpiq.comp (holLinear_const _ _))
  · refine LinearMap.ext fun x => ?_
    obtain ⟨u, w⟩ := x
    have h1 : ((u, w) : U × W) = (u, 0) + (0, w) := by simp
    rw [LinearMap.comp_apply, h1, map_add, ← he, map_add, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    simp [quotientMap]

/-- For a quotient map onto a space of the dimension of `W`, bijectivity on `W` is transversality
of the kernel to `W`. -/
theorem quotient_restriction_iff (piq : (U × W) →ₗ[ℂ] F)
    (hd : Module.finrank ℂ F = Module.finrank ℂ W) :
    Function.Bijective (piq.comp (LinearMap.inr ℂ U W)) ↔
      Disjoint piq.ker (LinearMap.inr ℂ U W).range := by
  constructor
  · intro hb
    rw [Submodule.disjoint_def]
    rintro x hx ⟨w, rfl⟩
    have : w = 0 := hb.1 (show piq.comp (LinearMap.inr ℂ U W) w =
      piq.comp (LinearMap.inr ℂ U W) 0 by rw [map_zero]; exact LinearMap.mem_ker.1 hx)
    simp [this]
  · intro hdis
    have hi : Function.Injective (piq.comp (LinearMap.inr ℂ U W)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      have := (Submodule.disjoint_def.1 hdis) (LinearMap.inr ℂ U W w) hw ⟨w, rfl⟩
      simpa using this
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).1 hi⟩

/-- Two surjections with the same kernel differ by a unique isomorphism of their targets. -/
theorem same_kernel_unique_target [FiniteDimensional ℂ F'] (piq : (U × W) →ₗ[ℂ] F) (piq' : (U × W) →ₗ[ℂ] F')
    (hs : Function.Surjective piq) (hs' : Function.Surjective piq') (hk : piq.ker = piq'.ker) :
    ∃! e : F ≃ₗ[ℂ] F', e.toLinearMap.comp piq = piq' := by
  refine ⟨(piq.quotKerEquivOfSurjective hs).symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    (piq'.quotKerEquivOfSurjective hs')), ?_, fun e' he' => ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [show (piq.quotKerEquivOfSurjective hs).symm (piq x) = Submodule.Quotient.mk x from
      (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm]
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  · refine LinearEquiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hs y
    have h1 := LinearMap.congr_fun he' x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      show (piq.quotKerEquivOfSurjective hs).symm (piq x) = Submodule.Quotient.mk x from
      (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The normalized quotient map does not depend on the choice of a quotient frame. -/
theorem quotient_frame_invariance [FiniteDimensional ℂ F'] (piq : (U × W) →ₗ[ℂ] F)
    (e : W ≃ₗ[ℂ] F) (k : F ≃ₗ[ℂ] F') :
    (e.trans k).symm.toLinearMap.comp (k.toLinearMap.comp piq) =
      e.symm.toLinearMap.comp piq := by
  ext x <;> simp

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] in
/-- A surjection restricted to a complement of its kernel is an isomorphism. -/
private theorem restrict_compl_bijective {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {f : X →ₗ[ℂ] Y} (hf : Function.Surjective f)
    {C : Submodule ℂ X} (hC : IsCompl f.ker C) : Function.Bijective (f.comp C.subtype) := by
  refine ⟨?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hx x.2)
  · obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ f.ker ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk', c, hc', hkc⟩ := Submodule.mem_sup.1 hx
    refine ⟨⟨c, hc'⟩, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, ← hkc, map_add,
      LinearMap.mem_ker.1 hk', zero_add]

/-- Two holomorphic families of surjections with the same kernels differ by a unique holomorphic
family of isomorphisms of their targets. -/
theorem same_kernel_target_holomorphic [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ F']
    (piq : S → (U × W) →ₗ[ℂ] F) (piq' : S → (U × W) →ₗ[ℂ] F')
    (hpiq : HolLinear (H := H) piq Set.univ) (hpiq' : HolLinear (H := H) piq' Set.univ)
    (hs : ∀ s, Function.Surjective (piq s)) (hs' : ∀ s, Function.Surjective (piq' s))
    (hk : ∀ s, (piq s).ker = (piq' s).ker) :
    ∃! e : S → F ≃ₗ[ℂ] F', HolLinear (H := H) (fun s => (e s).toLinearMap) Set.univ ∧
      ∀ s, (e s).toLinearMap.comp (piq s) = piq' s := by
  classical
  choose e he hu using fun s => same_kernel_unique_target (piq s) (piq' s) (hs s) (hs' s) (hk s)
  refine ⟨e, ⟨holLinear_of_local fun s₀ => ?_, he⟩, fun e' h' => funext fun s => hu s _ (h'.2 s)⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (piq s₀).ker
  let L : S → C →ₗ[ℂ] F := fun s => (piq s).comp C.subtype
  have hL0 : Function.Bijective (L s₀) := restrict_compl_bijective (hs s₀) hC
  have hd : Module.finrank ℂ C = Module.finrank ℂ F := (LinearEquiv.ofBijective _ hL0).finrank_eq
  have hLhol : HolLinear (H := H) L Set.univ := hpiq.comp (holLinear_const _ _)
  obtain ⟨hopen, G, hG, hGL⟩ := hLhol.local_inverse isOpen_univ hd
  refine ⟨⟨_, hopen⟩, ⟨trivial, hL0⟩, ?_⟩
  have h' : HolLinear (H := H) (fun s => (piq' s).comp (C.subtype.comp (G s)))
      (Set.univ ∩ {s | Function.Bijective (L s)}) :=
    (hpiq'.mono Set.inter_subset_left).comp ((holLinear_const C.subtype _).comp hG)
  refine h'.congr fun s hs' => LinearMap.ext fun y => ?_
  have hLG := LinearMap.congr_fun (hGL s hs'.2).2 y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, L, Submodule.subtype_apply] at hLG
  have := LinearMap.congr_fun (he s) ((G s y : C) : U × W)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLG] at this
  simpa using this

end N04

section N05
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {U : Type u} {W : Type v} {E : Type w}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup E] [Module ℂ E]

/-- A family of subspaces is a holomorphic rank-`n` subbundle over the set `O` when it has local
holomorphic injective frames on open subsets of `O` around each of its points. -/
def HolPlaneOn (P : S → Submodule ℂ E) (n : ℕ) (O : Set S) : Prop :=
  ∀ s ∈ O, ∃ V : TopologicalSpace.Opens S, s ∈ V ∧ (V : Set S) ⊆ O ∧
    ∃ A : S → (Fin n → ℂ) →ₗ[ℂ] E, HolLinear (H := H) A V ∧
      ∀ t ∈ V, Function.Injective (A t) ∧ (A t).range = P t

/-- Transversality of a holomorphic subbundle of the dimension of `U` to `W` is an open
condition. -/
theorem graph_domain_open [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (P : S → Submodule ℂ (U × W)) (hP : HolPlane (H := H) P (Module.finrank ℂ U)) :
    IsOpen {s | Disjoint (P s) (LinearMap.inr ℂ U W).range} := by
  refine isOpen_iff_forall_mem_open.2 fun s₀ _ => ?_
  obtain ⟨O, hs, A, hA, hfr⟩ := hP s₀
  let C : S → (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] U := fun t => (LinearMap.fst ℂ U W).comp (A t)
  have hC : HolLinear (H := H) C O := fun v => (hA v).map (LinearMap.fst ℂ U W)
  have key : ∀ t ∈ O, Disjoint (P t) (LinearMap.inr ℂ U W).range ↔ Function.Bijective (C t) := by
    intro t ht
    obtain ⟨hinj, hr⟩ := hfr t ht
    constructor
    · intro hdis
      have hi : Function.Injective (C t) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        have hmem : A t v ∈ P t := hr ▸ LinearMap.mem_range_self _ v
        have hw : A t v ∈ (LinearMap.inr ℂ U W).range := ⟨(A t v).2, Prod.ext hv.symm rfl⟩
        exact hinj (((Submodule.disjoint_def.1 hdis) _ hmem hw).trans (map_zero _).symm)
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Module.finrank_fin_fun ℂ)).1 hi⟩
    · intro hb
      rw [Submodule.disjoint_def]
      intro x hx hw
      rw [← hr] at hx
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, hw⟩ := hw
      have : C t v = 0 := by simp [C, ← hw]
      rw [show v = 0 from hb.1 (this.trans (map_zero _).symm), map_zero]
  obtain ⟨hopen, -⟩ := hC.local_inverse O.isOpen (Module.finrank_fin_fun ℂ)
  refine ⟨O ∩ {t | Function.Bijective (C t)}, fun t ht => (key t ht.1).2 ht.2, hopen,
    hs, (key s₀ hs).1 ‹_›⟩

/-- Holomorphic families of linear maps pull back along holomorphic maps of the base. -/
theorem graph_holomorphic_pullback {H' : Type w'} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {T : Type t} [TopologicalSpace T] [ChartedSpace H' T]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    [FiniteDimensional ℂ H'] [IsManifold 𝓘(ℂ,H') 1 T] [T2Space T] [SecondCountableTopology T]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (Z : S → U →ₗ[ℂ] W) (O : Set S) (hZ : HolLinear (H := H) Z O)
    (f : T → S) (hf : ContMDiff 𝓘(ℂ,H') 𝓘(ℂ,H) 1 f) :
    HolLinear (H := H') (Z ∘ f) (f ⁻¹' O) :=
  fun u ell => (hZ u ell).comp hf.contMDiffOn fun _ ht => ht

/-- Normalization of a holomorphic subbundle of a split pair of bundles, given by local
trivializations of the summands: the normalized bundle map is unique and holomorphic in every
trivialization. -/
theorem relative_normalization [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {BU : S → Type u} {BW : S → Type v}
    [∀ s, AddCommGroup (BU s)] [∀ s, Module ℂ (BU s)]
    [∀ s, AddCommGroup (BW s)] [∀ s, Module ℂ (BW s)]
    (J : Type w) (O : J → TopologicalSpace.Opens S) (hcover : ∀ s, ∃ j, s ∈ O j)
    (tu : ∀ j : J, ∀ s : S, BU s ≃ₗ[ℂ] U) (tw : ∀ j : J, ∀ s : S, BW s ≃ₗ[ℂ] W)
    (P : ∀ s, Submodule ℂ (BU s × BW s))
    (hP : ∀ j, HolPlaneOn (H := H)
      (fun s => (P s).map ((tu j s).prodCongr (tw j s)).toLinearMap) (Module.finrank ℂ U) (O j))
    (ht : ∀ s, Disjoint (P s) (LinearMap.inr ℂ (BU s) (BW s)).range) :
    ∃! Z : ∀ s, BU s →ₗ[ℂ] BW s,
      (∀ s, P s = kernelPlane (Z s)) ∧
      ∀ j, HolLinear (H := H)
        (fun s => (tw j s).toLinearMap.comp ((Z s).comp (tu j s).symm.toLinearMap)) (O j) := by
  classical
  have hZex : ∀ s, ∃ Z : BU s →ₗ[ℂ] BW s, P s = kernelPlane Z := by
    intro s
    obtain ⟨j, hj⟩ := hcover s
    have := LinearEquiv.finiteDimensional (tu j s).symm
    have := LinearEquiv.finiteDimensional (tw j s).symm
    obtain ⟨V, hsV, -, A, -, hfr⟩ := hP j s hj
    obtain ⟨hinj, hr⟩ := hfr s hsV
    have hd : Module.finrank ℂ (P s) = Module.finrank ℂ (BU s) := by
      rw [(tu j s).finrank_eq, ← Module.finrank_fin_fun ℂ (n := Module.finrank ℂ U),
        ← LinearMap.finrank_range_of_inj hinj, hr,
        LinearEquiv.finrank_map_eq]
    exact exists_kernelPlane (P s) hd (ht s)
  choose Z hZ using hZex
  refine ⟨Z, ⟨hZ, fun j => ?_⟩, fun Z' hZ' => funext fun s =>
    kernelPlane_inj ((hZ'.1 s).symm.trans (hZ s))⟩
  refine fun u ell => contMDiffOn_of_locally_contMDiffOn fun s hs => ?_
  obtain ⟨V, hsV, hVO, A, hA, hfr⟩ := hP j s hs
  refine ⟨V, V.isOpen, hsV, ?_⟩
  have : HolLinear (H := H)
      (fun s => (tw j s).toLinearMap.comp ((Z s).comp (tu j s).symm.toLinearMap)) V := by
    refine holLinear_of_frame hA fun t htV => ⟨(hfr t htV).1, (hfr t htV).2.trans ?_⟩
    show Submodule.map _ (P t) = _
    rw [hZ t]
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
      Prod.exists, Prod.mk.injEq]
    rw [mem_kernelPlane_iff]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have := (mem_kernelPlane_iff _ _).1 hab
      simp only at this
      simp [this]
    · intro hxy
      refine ⟨(tu j t).symm x, (tw j t).symm y, ?_, by simp, by simp⟩
      rw [mem_kernelPlane_iff]
      simp only at hxy ⊢
      rw [hxy]
      simp
  exact (this u ell).mono Set.inter_subset_right

/-- The normalized bundle map in one pair of trivializations determines it in any other. -/
theorem relative_coordinate_change [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {BU : Type u} {BW : Type v}
    [AddCommGroup BU] [Module ℂ BU] [AddCommGroup BW] [Module ℂ BW]
    (Z : BU →ₗ[ℂ] BW) (tu tu' : BU ≃ₗ[ℂ] U) (tw tw' : BW ≃ₗ[ℂ] W) :
    tw'.toLinearMap.comp (Z.comp tu'.symm.toLinearMap) =
      (tw.symm.trans tw').toLinearMap.comp
        ((tw.toLinearMap.comp (Z.comp tu.symm.toLinearMap)).comp (tu'.symm.trans tu).toLinearMap) := by
  ext x
  simp

/-- The tautological line of the projective line takes the value of the excluded complement, so
it does not lie in a single graph chart. -/
theorem tautological_misses_fixed_chart :
    ∃ p : Projectivization ℂ (ℂ × ℂ), p.submodule = (LinearMap.inr ℂ ℂ ℂ).range := by
  refine ⟨Projectivization.mk ℂ ((0 : ℂ), (1 : ℂ)) (by simp), ?_⟩
  rw [Projectivization.submodule_mk]
  ext ⟨x, y⟩
  simp only [Submodule.mem_span_singleton, LinearMap.mem_range, LinearMap.inr_apply,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]

end N05

section N06
variable {E : Type u} {F : Type v}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- A functional vanishing on the kernel of a surjection factors uniquely through it. -/
theorem annihilator_factorization [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (piq : E →ₗ[ℂ] F) (hpiq : Function.Surjective piq)
    (ell : Module.Dual ℂ E) (hell : ∀ x ∈ piq.ker, ell x = 0) :
    ∃! φ : Module.Dual ℂ F, φ.comp piq = ell := by
  have hmem : ell ∈ piq.ker.dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 hell
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨φ, hφ⟩ := hmem
  exact ⟨φ, hφ, fun ψ hψ => LinearMap.dualMap_injective_of_surjective hpiq (hψ.trans hφ.symm)⟩

/-- The annihilator of the kernel of a linear map is the image of its dual map. -/
theorem annihilator_kernel [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (piq : E →ₗ[ℂ] F) : piq.ker.dualAnnihilator = piq.dualMap.range :=
  (LinearMap.range_dualMap_eq_dualAnnihilator_ker piq).symm

/-- The annihilator of the kernel plane is the row plane. -/
theorem annihilator_graph [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (Z : E →ₗ[ℂ] F) : (kernelPlane Z).dualAnnihilator = rowPlane Z :=
  annihilator_kernel (quotientMap Z)

end N06

section N07
variable {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The annihilator of a subspace has the complementary dimension. -/
theorem annihilator_finrank (P : Submodule ℂ E) :
    Module.finrank ℂ P.dualAnnihilator = Module.finrank ℂ E - Module.finrank ℂ P := by
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  omega

/-- A subspace is the common kernel of its annihilator. -/
theorem double_annihilator (P : Submodule ℂ E) : P.dualAnnihilator.dualCoannihilator = P :=
  Subspace.dualAnnihilator_dualCoannihilator_eq

/-- The kernel plane is the common kernel of the row plane. -/
theorem annihilator_row {F : Type v} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] (Z : E →ₗ[ℂ] F) : (rowPlane Z).dualCoannihilator = kernelPlane Z := by
  rw [← annihilator_graph, double_annihilator]

end N07

section N08
variable {U : Type u} {W : Type v}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

/-- Restriction to `W` of the functionals vanishing on `P`. -/
def restrictAnnihilator (P : Submodule ℂ (U × W)) :
    P.dualAnnihilator →ₗ[ℂ] Module.Dual ℂ W :=
  (LinearMap.inr ℂ U W).dualMap.comp P.dualAnnihilator.subtype

theorem restrictAnnihilator_apply (P : Submodule ℂ (U × W))
    (ell : P.dualAnnihilator) (w : W) : restrictAnnihilator P ell w = ell.val (0,w) := rfl

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
/-- Restriction to a subspace `Q` of the functionals vanishing on `P` is injective exactly when
`P + Q` is everything. -/
private theorem annihilator_restrict_injective_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P Q : Submodule ℂ E) :
    Function.Injective (fun ell : P.dualAnnihilator => ell.val.comp Q.subtype) ↔ P ⊔ Q = ⊤ := by
  let r : P.dualAnnihilator →ₗ[ℂ] Module.Dual ℂ Q := Q.subtype.dualMap.comp P.dualAnnihilator.subtype
  change Function.Injective r ↔ _
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.dualAnnihilator_sup_eq,
    ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h ell hell
    have h1 := h ⟨ell, (Submodule.mem_inf.1 hell).1⟩ (LinearMap.mem_ker.2 (LinearMap.ext fun w =>
      (Submodule.mem_dualAnnihilator _).1 (Submodule.mem_inf.1 hell).2 _ w.2))
    exact congrArg Subtype.val h1
  · intro h ell hell
    refine Subtype.ext (h ell.val (Submodule.mem_inf.2 ⟨ell.2, ?_⟩))
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 hell) ⟨w, hw⟩

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
/-- Restriction to a subspace `Q` of the functionals vanishing on `P` is surjective exactly when
`P ∩ Q = 0`. -/
private theorem annihilator_restrict_surjective_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P Q : Submodule ℂ E) :
    Function.Surjective (fun ell : P.dualAnnihilator => ell.val.comp Q.subtype) ↔
      Disjoint P Q := by
  constructor
  · intro h
    rw [Submodule.disjoint_def]
    intro x hx hxQ
    suffices (⟨x, hxQ⟩ : Q) = 0 from congrArg Subtype.val this
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    obtain ⟨ell, hell⟩ := h φ
    rw [← hell]
    exact (Submodule.mem_dualAnnihilator _).1 ell.2 _ hx
  · intro hdis φ
    let j : Q →ₗ[ℂ] E ⧸ P := P.mkQ.comp Q.subtype
    have hj : LinearMap.ker j = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hP : (w : E) ∈ P := (Submodule.Quotient.mk_eq_zero P).1 hw
      exact Subtype.ext ((Submodule.disjoint_def.1 hdis) _ hP w.2)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective j hj
    refine ⟨⟨(φ.comp g).comp P.mkQ, (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_⟩, ?_⟩
    · simp [(Submodule.Quotient.mk_eq_zero P).2 hx]
    · refine LinearMap.ext fun w => ?_
      have := LinearMap.congr_fun hg w
      simp only [LinearMap.comp_apply, LinearMap.id_apply, j, Submodule.mkQ_apply,
        Submodule.subtype_apply] at this
      simp [this]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
private theorem restrictAnnihilator_eq (P : Submodule ℂ (U × W)) :
    ⇑(restrictAnnihilator P) = (LinearEquiv.ofInjective _ (LinearMap.inr_injective (R := ℂ)
      (M := U) (M₂ := W))).dualMap ∘ (fun ell : P.dualAnnihilator =>
        ell.val.comp (LinearMap.inr ℂ U W).range.subtype) := rfl

private theorem restrictAnnihilator_injective_iff (P : Submodule ℂ (U × W)) :
    Function.Injective (restrictAnnihilator P) ↔ P ⊔ (LinearMap.inr ℂ U W).range = ⊤ := by
  rw [restrictAnnihilator_eq, EquivLike.comp_injective, annihilator_restrict_injective_iff]

private theorem restrictAnnihilator_surjective_iff (P : Submodule ℂ (U × W)) :
    Function.Surjective (restrictAnnihilator P) ↔ Disjoint P (LinearMap.inr ℂ U W).range := by
  rw [restrictAnnihilator_eq, EquivLike.comp_surjective, annihilator_restrict_surjective_iff]

/-- Restriction of the annihilator of `P` to `W` is injective exactly when `P + W` is everything,
surjective exactly when `P ∩ W = 0`, and bijective exactly when `P` and `W` are complements. -/
theorem dual_transversality (P : Submodule ℂ (U × W)) :
    (Function.Injective (restrictAnnihilator P) ↔ P ⊔ (LinearMap.inr ℂ U W).range = ⊤) ∧
    (Function.Surjective (restrictAnnihilator P) ↔ Disjoint P (LinearMap.inr ℂ U W).range) ∧
    (Function.Bijective (restrictAnnihilator P) ↔ IsCompl P (LinearMap.inr ℂ U W).range) := by
  refine ⟨restrictAnnihilator_injective_iff P, restrictAnnihilator_surjective_iff P, ?_⟩
  rw [Function.Bijective, restrictAnnihilator_injective_iff, restrictAnnihilator_surjective_iff,
    isCompl_iff, codisjoint_iff, and_comm]

/-- For a subspace of the dimension of `U`, bijectivity of the restricted annihilator is
transversality to `W`. -/
theorem dual_transversality_of_rank (P : Submodule ℂ (U × W))
    (h : Module.finrank ℂ P = Module.finrank ℂ U) :
    Function.Bijective (restrictAnnihilator P) ↔ Disjoint P (LinearMap.inr ℂ U W).range := by
  refine ⟨fun hb => (restrictAnnihilator_surjective_iff P).1 hb.2, fun hdis =>
    ⟨(restrictAnnihilator_injective_iff P).2 ?_, (restrictAnnihilator_surjective_iff P).2 hdis⟩⟩
  refine Submodule.eq_top_of_finrank_eq ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.inr ℂ U W).range
  rw [disjoint_iff.1 hdis, finrank_bot, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    h] at h1
  rw [Module.finrank_prod]
  omega

end N08

section N09
variable {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
variable {E : Type u} {F : Type v}
variable [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- Near each point of an open set where a holomorphic family of linear maps is surjective, its
kernels have holomorphic injective frames. -/
private theorem holPlane_ker {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {L : S → X →ₗ[ℂ] Y}
    {O : TopologicalSpace.Opens S} (hL : HolLinear (H := H) L O)
    (hs : ∀ t ∈ O, Function.Surjective (L t)) {k : ℕ}
    (hk : k + Module.finrank ℂ Y = Module.finrank ℂ X) {s₀ : S} (h₀ : s₀ ∈ O) :
    ∃ V : TopologicalSpace.Opens S, s₀ ∈ V ∧ (V : Set S) ⊆ O ∧
      ∃ A : S → (Fin k → ℂ) →ₗ[ℂ] X, HolLinear (H := H) A V ∧
        ∀ t ∈ V, Function.Injective (A t) ∧ (A t).range = (L t).ker := by
  have hker : ∀ t ∈ O, Module.finrank ℂ (L t).ker = k := by
    intro t ht
    have := LinearMap.finrank_range_add_finrank_ker (L t)
    rw [LinearMap.range_eq_top.2 (hs t ht), finrank_top] at this
    omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (L s₀).ker
  let M : S → C →ₗ[ℂ] Y := fun t => (L t).comp C.subtype
  have hM0 : Function.Bijective (M s₀) := restrict_compl_bijective (hs s₀ h₀) hC
  have hMd : Module.finrank ℂ C = Module.finrank ℂ Y := (LinearEquiv.ofBijective _ hM0).finrank_eq
  have hMhol : HolLinear (H := H) M O := hL.comp (holLinear_const _ _)
  obtain ⟨hopen, G, hG, hGM⟩ := hMhol.local_inverse O.isOpen hMd
  let e : (Fin k → ℂ) ≃ₗ[ℂ] (L s₀).ker :=
    (Module.finBasisOfFinrankEq ℂ _ (hker s₀ h₀)).equivFun.symm
  let A : S → (Fin k → ℂ) →ₗ[ℂ] X := fun t =>
    (LinearMap.id - C.subtype.comp ((G t).comp (L t))).comp ((L s₀).ker.subtype.comp e.toLinearMap)
  refine ⟨⟨_, hopen⟩, ⟨h₀, hM0⟩, Set.inter_subset_left, A, fun v => ?_, fun t ht => ?_⟩
  · have h1 : HolVec (H := H) (fun t => L t ((L s₀).ker.subtype (e v)))
        ((O : Set S) ∩ {t | Function.Bijective (M t)}) :=
      (hL _).mono Set.inter_subset_left
    have : HolVec (H := H) (fun t => ((L s₀).ker.subtype (e v)) +
        -C.subtype (G t (L t ((L s₀).ker.subtype (e v)))))
        ((O : Set S) ∩ {t | Function.Bijective (M t)}) :=
      (holVec_const _ _).add ((hG.apply h1).map C.subtype).neg
    refine this.congr fun t _ => ?_
    simp [A, sub_eq_add_neg]
  · obtain ⟨htO, htb⟩ := ht
    have hMG := hGM t htb
    have hLA : ∀ v, L t (A t v) = 0 := by
      intro v
      have := LinearMap.congr_fun hMG.2 (L t ((L s₀).ker.subtype (e v)))
      simp only [M, LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] at this
      simp [A, this]
    have hinj : Function.Injective (A t) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hv' : ((e v : (L s₀).ker) : X) =
          C.subtype (G t (L t ((L s₀).ker.subtype (e v)))) := by
        have := hv
        simp only [A, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          Submodule.subtype_apply, LinearEquiv.coe_coe, sub_eq_zero] at this
        exact this
      have h0 : ((e v : (L s₀).ker) : X) = 0 :=
        (Submodule.disjoint_def.1 hC.disjoint) _ (e v).2 (hv' ▸ Submodule.coe_mem _)
      have : e v = 0 := Subtype.ext h0
      simpa using this
    refine ⟨hinj, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hLA v
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hker t htO]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem HolPlane.map_equiv {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {P : S → Submodule ℂ X} {n : ℕ} (hP : HolPlane (H := H) P n) (b : X ≃ₗ[ℂ] Y) :
    HolPlane (H := H) (fun s => (P s).map b.toLinearMap) n := by
  intro s
  obtain ⟨O, hs, A, hA, hfr⟩ := hP s
  refine ⟨O, hs, fun t => b.toLinearMap.comp (A t), fun v => (hA v).map _, fun t ht => ?_⟩
  refine ⟨b.injective.comp (hfr t ht).1, ?_⟩
  rw [LinearMap.range_comp, (hfr t ht).2]

/-- The annihilators of a holomorphic rank-`n` subbundle form a holomorphic subbundle of the dual
of the complementary rank. -/
theorem holomorphic_annihilator [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (P : S → Submodule ℂ E) (n : ℕ)
    (h : HolPlane (H := H) P n) :
    HolPlane (H := H) (fun s => (P s).dualAnnihilator) (Module.finrank ℂ E - n) := by
  intro s₀
  obtain ⟨O, hs, A, hA, hfr⟩ := h s₀
  have hn : n ≤ Module.finrank ℂ E := by
    have := LinearMap.finrank_le_finrank_of_injective (hfr s₀ hs).1
    rwa [Module.finrank_fin_fun] at this
  let L : S → Module.Dual ℂ E →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) := fun t => (A t).dualMap
  have hL : HolLinear (H := H) L O := fun ell =>
    holVec_of_coord (Pi.basisFun ℂ (Fin n)).dualBasis fun i => by
      simpa [L] using (hA (Pi.basisFun ℂ (Fin n) i)) ell
  have hk : (Module.finrank ℂ E - n) + Module.finrank ℂ (Module.Dual ℂ (Fin n → ℂ)) =
      Module.finrank ℂ (Module.Dual ℂ E) := by
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    omega
  obtain ⟨V, hsV, hVO, B, hB, hBfr⟩ :=
    holPlane_ker hL (fun t ht => LinearMap.dualMap_surjective_of_injective (hfr t ht).1) hk hs
  refine ⟨V, hsV, B, hB, fun t ht => ⟨(hBfr t ht).1, ?_⟩⟩
  rw [(hBfr t ht).2, LinearMap.ker_dualMap_eq_dualAnnihilator_range, (hfr t (hVO ht)).2]

/-- Holomorphic annihilators transported to a second carrier by a perfect pairing. -/
theorem perfect_pairing_annihilator [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (b : F ≃ₗ[ℂ] Module.Dual ℂ E)
    (P : S → Submodule ℂ E) (n : ℕ) (h : HolPlane (H := H) P n) :
    HolPlane (H := H) (fun s => (P s).dualAnnihilator.comap b.toLinearMap)
      (Module.finrank ℂ E - n) := by
  have := (holomorphic_annihilator P n h).map_equiv b.symm
  simpa only [Submodule.comap_equiv_eq_map_symm] using this

/-- Double annihilation through a perfect pairing. -/
theorem perfect_pairing_double (b : F ≃ₗ[ℂ] Module.Dual ℂ E) (P : Submodule ℂ E) :
    {x : E | ∀ f : F, (∀ y ∈ P, b f y = 0) → b f x = 0} = (P : Set E) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    rw [← double_annihilator P, Submodule.mem_dualCoannihilator]
    intro ell hell
    have := hx (b.symm ell) (by simpa using (Submodule.mem_dualAnnihilator _).1 hell)
    simpa using this
  · intro hx f hf
    exact hf x hx

/-- Through a perfect pairing, restriction of the annihilator of `P` to `W` is an isomorphism
exactly when `P` and `W` are complements. -/
theorem perfect_pairing_complement (b : F ≃ₗ[ℂ] Module.Dual ℂ E)
    (P W : Submodule ℂ E) :
    (Function.Bijective (fun f : P.dualAnnihilator.comap b.toLinearMap =>
      (b f.val).comp W.subtype) ↔ IsCompl P W) := by
  let τ : P.dualAnnihilator.comap b.toLinearMap → P.dualAnnihilator := fun f => ⟨b f.val, f.2⟩
  have hτ : Function.Bijective τ := by
    refine ⟨fun f g hfg => Subtype.ext (b.injective (congrArg Subtype.val hfg)), fun ell =>
      ⟨⟨b.symm ell.val, by simp⟩, Subtype.ext (by simp [τ])⟩⟩
  have : (fun f : P.dualAnnihilator.comap b.toLinearMap => (b f.val).comp W.subtype) =
      (fun ell : P.dualAnnihilator => ell.val.comp W.subtype) ∘ τ := rfl
  rw [this, Function.Bijective.of_comp_iff _ hτ, Function.Bijective,
    annihilator_restrict_injective_iff, annihilator_restrict_surjective_iff, isCompl_iff,
    codisjoint_iff, and_comm]

end N09

section N10
variable {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The annihilator of the image `A P` is the image of the annihilator of `P` under the inverse
transpose of `A`. -/
theorem annihilator_map (A : E ≃ₗ[ℂ] E) (P : Submodule ℂ E) :
    (P.map A.toLinearMap).dualAnnihilator =
      P.dualAnnihilator.map A.symm.toLinearMap.dualMap := by
  ext ell
  simp only [Submodule.mem_dualAnnihilator, Submodule.mem_map, LinearEquiv.coe_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    refine ⟨ell.comp A.toLinearMap, fun x hx => h x hx, ?_⟩
    ext y
    simp
  · rintro ⟨μ, hμ, rfl⟩ x hx
    simpa using hμ x hx

/-- Equivariance of subspaces is equivalent to equivariance of their annihilators under the
inverse transpose. -/
theorem annihilator_equivariance_iff (A : E ≃ₗ[ℂ] E) (P Q : Submodule ℂ E) :
    P.map A.toLinearMap = Q ↔
      P.dualAnnihilator.map A.symm.toLinearMap.dualMap = Q.dualAnnihilator := by
  rw [← annihilator_map, Subspace.dualAnnihilator_inj]

/-- The inverse transpose preserves the evaluation pairing. -/
theorem dual_action_pairing (A : E ≃ₗ[ℂ] E) (ell : Module.Dual ℂ E) (x : E) :
    A.symm.toLinearMap.dualMap ell (A x) = ell x := by
  simp

/-- Pullback of a functional is precomposition. -/
theorem pullback_pairing (A : E →ₗ[ℂ] E) (ell : Module.Dual ℂ E) (x : E) :
    A.dualMap ell x = ell (A x) := rfl

/-- In dual bases, the inverse transpose has matrix `(M⁻¹)ᵀ` and the pullback has matrix `Mᵀ`. -/
theorem dual_matrix_dictionary {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (A : E ≃ₗ[ℂ] E) :
    LinearMap.toMatrix b.dualBasis b.dualBasis A.symm.toLinearMap.dualMap =
      (LinearMap.toMatrix b b A.toLinearMap)⁻¹.transpose ∧
    LinearMap.toMatrix b.dualBasis b.dualBasis A.toLinearMap.dualMap =
      (LinearMap.toMatrix b b A.toLinearMap).transpose := by
  have hinv : LinearMap.toMatrix b b A.symm.toLinearMap =
      (LinearMap.toMatrix b b A.toLinearMap)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← LinearMap.toMatrix_comp]
    simp
  refine ⟨?_, LinearMap.toMatrix_transpose _⟩
  rw [← hinv]
  exact LinearMap.toMatrix_transpose _

end N10

section N11
variable {U : Type u} {W : Type v} {U' : Type w} {W' : Type w'}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W']

/-- The denominator `H_M(Z) = [Z, 1] M|_{W'}` of a change of ambient columns. -/
def blockDenominator (Z : U →ₗ[ℂ] W) (M : (U' × W') →ₗ[ℂ] (U × W)) : W' →ₗ[ℂ] W :=
  (quotientMap Z).comp (M.comp (LinearMap.inr ℂ U' W'))

/-- The numerator `[Z, 1] M|_{U'}` of a change of ambient columns. -/
def blockNumerator (Z : U →ₗ[ℂ] W) (M : (U' × W') →ₗ[ℂ] (U × W)) : U' →ₗ[ℂ] W :=
  (quotientMap Z).comp (M.comp (LinearMap.inl ℂ U' W'))

/-- The transformed graph coordinate `F_M(Z) = H_M(Z)⁻¹ [Z, 1] M|_{U'}` on the domain where the
denominator is invertible. -/
def blockTransform (Z : U →ₗ[ℂ] W) (M : (U' × W') →ₗ[ℂ] (U × W))
    (h : Function.Bijective (blockDenominator Z M)) : U' →ₗ[ℂ] W' :=
  (LinearEquiv.ofBijective (blockDenominator Z M) h).symm.toLinearMap.comp (blockNumerator Z M)

/-- The block factorization `[Z, 1] M = H_M(Z) [F_M(Z), 1]`. -/
theorem block_factorization [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W'] (Z : U →ₗ[ℂ] W) (M : (U' × W') →ₗ[ℂ] (U × W))
    (h : Function.Bijective (blockDenominator Z M)) :
    (quotientMap Z).comp M = (blockDenominator Z M).comp (quotientMap (blockTransform Z M h)) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, w⟩ := x
  have h1 : ((u, w) : U' × W') = (u, 0) + (0, w) := by simp
  have h2 : blockDenominator Z M (blockTransform Z M h u) = blockNumerator Z M u :=
    (LinearEquiv.ofBijective (blockDenominator Z M) h).apply_symm_apply _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientMap_apply (blockTransform Z M h),
    map_add, h2, h1, map_add, map_add]
  rfl

/-- For an ambient isomorphism with equal second dimensions, the denominator is invertible exactly
when the transformed plane is transverse to `W'`. -/
theorem block_domain_iff [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W']
    (Z : U →ₗ[ℂ] W) (M : (U' × W') ≃ₗ[ℂ] (U × W))
    (hd : Module.finrank ℂ W' = Module.finrank ℂ W) :
    Function.Bijective (blockDenominator Z M.toLinearMap) ↔
      Disjoint ((kernelPlane Z).comap M.toLinearMap) (LinearMap.inr ℂ U' W').range := by
  have hinj : Function.Injective (blockDenominator Z M.toLinearMap) ↔
      Disjoint ((kernelPlane Z).comap M.toLinearMap) (LinearMap.inr ℂ U' W').range := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', Submodule.disjoint_def]
    constructor
    · rintro h x hx ⟨w, rfl⟩
      rw [h w hx, map_zero]
    · intro h w hw
      have := h _ hw ⟨w, rfl⟩
      simpa using this
  rw [← hinj]
  exact ⟨fun hb => hb.1, fun hi =>
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩⟩

/-- On the denominator domain, the inverse image of the kernel plane and the transported row plane
are the planes of the transformed coordinate. -/
theorem block_planes [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W'] (Z : U →ₗ[ℂ] W) (M : (U' × W') ≃ₗ[ℂ] (U × W))
    (h : Function.Bijective (blockDenominator Z M.toLinearMap)) :
    (kernelPlane Z).comap M.toLinearMap = kernelPlane (blockTransform Z M.toLinearMap h) ∧
    (rowPlane Z).map M.toLinearMap.dualMap = rowPlane (blockTransform Z M.toLinearMap h) := by
  have hf := block_factorization Z M.toLinearMap h
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Submodule.mem_comap, kernelPlane, LinearMap.mem_ker]
    rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply]
    exact ⟨fun h0 => h.1 (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
  · ext ell
    simp only [rowPlane, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨φ.comp (blockDenominator Z M.toLinearMap), ?_⟩
      ext x <;> simp only [LinearMap.dualMap_apply, LinearMap.comp_apply] <;>
        rw [← LinearMap.comp_apply (quotientMap Z), hf] <;> rfl
    · rintro ⟨ψ, rfl⟩
      let e := LinearEquiv.ofBijective _ h
      refine ⟨_, ⟨ψ.comp e.symm.toLinearMap, rfl⟩, ?_⟩
      ext x <;> simp only [LinearMap.dualMap_apply, LinearMap.comp_apply] <;>
        rw [← LinearMap.comp_apply (quotientMap Z), hf, LinearMap.comp_apply, LinearEquiv.coe_coe,
          show e.symm (blockDenominator Z M.toLinearMap _) = _ from e.symm_apply_apply _]

/-- The coordinate of the active image `A P_Z` is the transform by the inverse `A⁻¹`. -/
theorem active_graph [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W'] (Z : U →ₗ[ℂ] W) (A : (U × W) ≃ₗ[ℂ] (U' × W'))
    (h : Function.Bijective (blockDenominator Z A.symm.toLinearMap)) :
    (kernelPlane Z).map A.toLinearMap = kernelPlane (blockTransform Z A.symm.toLinearMap h) := by
  rw [Submodule.map_equiv_eq_comap_symm]
  exact (block_planes Z A.symm h).1

omit [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W'] in
private theorem holLinear_quotientMap {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S] {Z : S → U →ₗ[ℂ] W} {O : Set S}
    (hZ : HolLinear (H := H) Z O) : HolLinear (H := H) (fun s => quotientMap (Z s)) O :=
  fun x => (hZ x.1).add (holVec_const x.2 O)

/-- The denominator domain of a holomorphic family of ambient changes is open, and the transformed
coordinate is holomorphic on it. -/
theorem block_transform_holomorphic
    {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Type s} [TopologicalSpace S] [ChartedSpace H S]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W']
    (Z : S → U →ₗ[ℂ] W) (M : S → (U' × W') ≃ₗ[ℂ] (U × W))
    (hZ : HolLinear (H := H) Z Set.univ)
    (hM : HolLinear (H := H) (fun s => (M s).toLinearMap) Set.univ)
    (hd : Module.finrank ℂ W' = Module.finrank ℂ W) :
    IsOpen {s | Function.Bijective (blockDenominator (Z s) (M s).toLinearMap)} ∧
    ∃ F : S → U' →ₗ[ℂ] W',
      HolLinear (H := H) F {s | Function.Bijective (blockDenominator (Z s) (M s).toLinearMap)} ∧
      ∀ s (hs : Function.Bijective (blockDenominator (Z s) (M s).toLinearMap)),
        F s = blockTransform (Z s) (M s).toLinearMap hs := by
  have hden : HolLinear (H := H) (fun s => blockDenominator (Z s) (M s).toLinearMap) Set.univ :=
    (holLinear_quotientMap hZ).comp (hM.comp (holLinear_const _ _))
  have hnum : HolLinear (H := H) (fun s => blockNumerator (Z s) (M s).toLinearMap) Set.univ :=
    (holLinear_quotientMap hZ).comp (hM.comp (holLinear_const _ _))
  obtain ⟨hopen, G, hG, hGD⟩ := hden.local_inverse isOpen_univ hd
  simp only [Set.univ_inter] at hopen hG
  refine ⟨hopen, fun s => (G s).comp (blockNumerator (Z s) (M s).toLinearMap),
    hG.comp (hnum.mono (Set.subset_univ _)), fun s hs => ?_⟩
  refine LinearMap.ext fun u => ?_
  simp only [blockTransform, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.eq_symm_apply, LinearEquiv.ofBijective_apply]
  exact LinearMap.congr_fun (hGD s hs).2 _

end N11

section N12
variable {U : Type u} {W : Type v} {U' : Type w} {W' : Type w'}
variable {U'' : Type s} {W'' : Type t}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W']
variable [AddCommGroup U''] [Module ℂ U''] [AddCommGroup W''] [Module ℂ W'']

omit [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'']
  [Module ℂ U''] [AddCommGroup W''] [Module ℂ W''] in
private theorem quotientMap_inj {Z Z' : U →ₗ[ℂ] W} (h : quotientMap Z = quotientMap Z') :
    Z = Z' := by
  ext u
  simpa [quotientMap] using LinearMap.congr_fun h (u, 0)

/-- Coherence of block changes: `F_N(F_M(Z)) = F_{MN}(Z)` and `H_{MN}(Z) = H_M(Z) H_N(F_M(Z))`
whenever the three coordinates exist. -/
theorem block_comp [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U''] [FiniteDimensional ℂ W''] (Z : U →ₗ[ℂ] W)
    (M : (U' × W') ≃ₗ[ℂ] (U × W)) (N : (U'' × W'') ≃ₗ[ℂ] (U' × W'))
    (hM : Function.Bijective (blockDenominator Z M.toLinearMap))
    (hN : Function.Bijective (blockDenominator (blockTransform Z M.toLinearMap hM) N.toLinearMap))
    (hMN : Function.Bijective (blockDenominator Z (M.toLinearMap.comp N.toLinearMap))) :
    blockTransform (blockTransform Z M.toLinearMap hM) N.toLinearMap hN =
      blockTransform Z (M.toLinearMap.comp N.toLinearMap) hMN ∧
    blockDenominator Z (M.toLinearMap.comp N.toLinearMap) =
      (blockDenominator Z M.toLinearMap).comp
        (blockDenominator (blockTransform Z M.toLinearMap hM) N.toLinearMap) := by
  set F := blockTransform Z M.toLinearMap hM
  have e2 : (quotientMap Z).comp (M.toLinearMap.comp N.toLinearMap) =
      ((blockDenominator Z M.toLinearMap).comp (blockDenominator F N.toLinearMap)).comp
        (quotientMap (blockTransform F N.toLinearMap hN)) := by
    rw [← LinearMap.comp_assoc, block_factorization Z M.toLinearMap hM, LinearMap.comp_assoc,
      block_factorization F N.toLinearMap hN, LinearMap.comp_assoc]
  have hden : blockDenominator Z (M.toLinearMap.comp N.toLinearMap) =
      (blockDenominator Z M.toLinearMap).comp (blockDenominator F N.toLinearMap) := by
    have := congrArg (fun L => L.comp (LinearMap.inr ℂ U'' W'')) e2
    simp only [LinearMap.comp_assoc, quotientMap_comp_inr, LinearMap.comp_id] at this
    exact this
  refine ⟨quotientMap_inj ?_, hden⟩
  have e1 := block_factorization Z (M.toLinearMap.comp N.toLinearMap) hMN
  rw [e1, hden] at e2
  exact (LinearMap.cancel_left hMN.1 |>.1 (hden ▸ e2)).symm

/-- Inverse chart changes: `F_{M⁻¹}(F_M(Z)) = Z`, with an invertible denominator. -/
theorem block_inverse [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U'] [FiniteDimensional ℂ W'] (Z : U →ₗ[ℂ] W) (M : (U' × W') ≃ₗ[ℂ] (U × W))
    (hM : Function.Bijective (blockDenominator Z M.toLinearMap)) :
    ∃ hN : Function.Bijective (blockDenominator (blockTransform Z M.toLinearMap hM) M.symm.toLinearMap),
      blockTransform (blockTransform Z M.toLinearMap hM) M.symm.toLinearMap hN = Z := by
  set F := blockTransform Z M.toLinearMap hM
  let e := LinearEquiv.ofBijective _ hM
  have hq : (quotientMap F).comp M.symm.toLinearMap = e.symm.toLinearMap.comp (quotientMap Z) := by
    have := congrArg (fun L => e.symm.toLinearMap.comp (L.comp M.symm.toLinearMap))
      (block_factorization Z M.toLinearMap hM)
    simp only [LinearMap.comp_assoc] at this
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun this x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1]
    exact (e.symm_apply_apply _).symm
  have hden : blockDenominator F M.symm.toLinearMap = e.symm.toLinearMap := by
    have := congrArg (fun L => L.comp (LinearMap.inr ℂ U W)) hq
    simp only [LinearMap.comp_assoc, quotientMap_comp_inr, LinearMap.comp_id] at this
    exact this
  have hN : Function.Bijective (blockDenominator F M.symm.toLinearMap) := by
    rw [hden]; exact e.symm.bijective
  refine ⟨hN, quotientMap_inj ?_⟩
  have h2 := block_factorization F M.symm.toLinearMap hN
  rw [hq, hden] at h2
  exact (LinearMap.cancel_left e.symm.injective |>.1 h2).symm

/-- An invertible ambient change need not preserve the denominator domain: the swap at `Z = 0`
has zero denominator. -/
theorem swap_boundary :
    blockDenominator (0 : ℂ →ₗ[ℂ] ℂ) (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap = 0 := by
  ext
  simp [blockDenominator, quotientMap]

/-- The identity change leaves the coordinate unchanged. -/
theorem block_identity [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : U →ₗ[ℂ] W)
    (h : Function.Bijective (blockDenominator Z LinearMap.id)) :
    blockTransform Z LinearMap.id h = Z := by
  have hd : blockDenominator Z LinearMap.id = LinearMap.id := by
    simp only [blockDenominator, LinearMap.id_comp, quotientMap_comp_inr]
  refine LinearMap.ext fun u => ?_
  simp only [blockTransform, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, hd]
  simp [blockNumerator, quotientMap]

end N12

section N13
variable {G : Type w} [Group G] {S : Type s} [MulAction G S]
variable {U : Type u} {W : Type v}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

/-- The quotient factor `R = H_{A⁻¹}(Z)⁻¹` of an ambient change `A`. -/
def quotientFactor (Z : U →ₗ[ℂ] W) (A : (U × W) ≃ₗ[ℂ] (U × W))
    (h : Function.Bijective (blockDenominator Z A.symm.toLinearMap)) : W ≃ₗ[ℂ] W :=
  (LinearEquiv.ofBijective (blockDenominator Z A.symm.toLinearMap) h).symm

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
private theorem kernelPlane_disjoint (Z : U →ₗ[ℂ] W) :
    Disjoint (kernelPlane Z) (LinearMap.inr ℂ U W).range := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨w, rfl⟩
  have := (mem_kernelPlane_iff Z _).1 hx
  simp only [LinearMap.inr_apply, map_zero, neg_zero] at this
  simp [this]

/-- Equivariance of a family of kernel planes under an action and a linear cocycle is the graph
equation `Z_{gs} = F_{A_g⁻¹}(Z_s)`, all of whose denominators are then invertible. -/
theorem graph_equivariance_iff {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℂ H]
    [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (Z : S → U →ₗ[ℂ] W)
    (A : G → S → (U × W) ≃ₗ[ℂ] (U × W))
    (hbase : ∀ g : G, ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,H) 1 (fun s : S => g • s))
    (hZhol : HolLinear (H := H) Z Set.univ)
    (hAhol : ∀ g : G, HolLinear (H := H) (fun s => (A g s).toLinearMap) Set.univ) :
    (∀ g s, (kernelPlane (Z s)).map (A g s).toLinearMap = kernelPlane (Z (g • s))) ↔
    ∃ h : ∀ g s, Function.Bijective (blockDenominator (Z s) (A g s).symm.toLinearMap),
      ∀ g s, Z (g • s) = blockTransform (Z s) (A g s).symm.toLinearMap (h g s) := by
  constructor
  · intro heq
    have hb : ∀ g s, Function.Bijective (blockDenominator (Z s) (A g s).symm.toLinearMap) := by
      intro g s
      rw [block_domain_iff _ _ rfl, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm,
        heq]
      exact kernelPlane_disjoint _
    exact ⟨hb, fun g s => kernelPlane_inj (((heq g s).symm.trans (active_graph _ _ _)))⟩
  · rintro ⟨hb, hZ⟩ g s
    rw [active_graph _ _ (hb g s), ← hZ]

/-- The quotient covariance `Π_{Z_{gs}} A_g = R_g(s) Π_{Z_s}` of an equivariant graph and the
cocycle law `R_{gk}(s) = R_g(ks) R_k(s)`. -/
theorem quotient_cocycle {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℂ H]
    [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S] (Z : S → U →ₗ[ℂ] W)
    (A : G → S → (U × W) ≃ₗ[ℂ] (U × W))
    (hbase : ∀ g : G, ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,H) 1 (fun s : S => g • s))
    (hZhol : HolLinear (H := H) Z Set.univ)
    (hAhol : ∀ g : G, HolLinear (H := H) (fun s => (A g s).toLinearMap) Set.univ)
    (hA : ∀ g h s, (A (g*h) s).toLinearMap =
      (A g (h • s)).toLinearMap.comp (A h s).toLinearMap)
    (h : ∀ g s, Function.Bijective (blockDenominator (Z s) (A g s).symm.toLinearMap))
    (hZ : ∀ g s, Z (g • s) = blockTransform (Z s) (A g s).symm.toLinearMap (h g s)) :
    (∀ g s, (quotientMap (Z (g • s))).comp (A g s).toLinearMap =
      (quotientFactor (Z s) (A g s) (h g s)).toLinearMap.comp (quotientMap (Z s))) ∧
    (∀ g k s, (quotientFactor (Z s) (A (g*k) s) (h (g*k) s)).toLinearMap =
      (quotientFactor (Z (k • s)) (A g (k • s)) (h g (k • s))).toLinearMap.comp
        (quotientFactor (Z s) (A k s) (h k s)).toLinearMap) := by
  have hcov : ∀ g s, (quotientMap (Z (g • s))).comp (A g s).toLinearMap =
      (quotientFactor (Z s) (A g s) (h g s)).toLinearMap.comp (quotientMap (Z s)) := by
    intro g s
    have hf := block_factorization (Z s) (A g s).symm.toLinearMap (h g s)
    rw [← hZ g s] at hf
    refine LinearMap.ext fun x => ?_
    have := LinearMap.congr_fun hf (A g s x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, quotientFactor, this]
    exact ((LinearEquiv.ofBijective _ (h g s)).symm_apply_apply _).symm
  refine ⟨hcov, fun g k s => ?_⟩
  have hsurj : Function.Surjective (quotientMap (Z s)) := fun w => ⟨(0, w), by simp [quotientMap]⟩
  refine (LinearMap.cancel_right hsurj).1 ?_
  rw [← hcov, LinearMap.comp_assoc, ← hcov, ← LinearMap.comp_assoc, ← hcov, hA,
    ← LinearMap.comp_assoc, mul_smul]

/-- The quotient factor of a holomorphic graph under a holomorphic ambient family with invertible
denominators is holomorphic. -/
theorem quotientFactor_holomorphic {H : Type h} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace S] [ChartedSpace H S]
    [FiniteDimensional ℂ H] [IsManifold 𝓘(ℂ,H) 1 S] [T2Space S] [SecondCountableTopology S]
    (Z : S → U →ₗ[ℂ] W) (A : S → (U × W) ≃ₗ[ℂ] (U × W))
    (hZ : HolLinear (H := H) Z Set.univ)
    (hA : HolLinear (H := H) (fun s => (A s).toLinearMap) Set.univ)
    (hd : ∀ s, Function.Bijective (blockDenominator (Z s) (A s).symm.toLinearMap)) :
    HolLinear (H := H) (fun s => (quotientFactor (Z s) (A s) (hd s)).toLinearMap) Set.univ := by
  have hAi : HolLinear (H := H) (fun s => (A s).symm.toLinearMap) Set.univ :=
    hA.inverse rfl fun s _ => LinearMap.ext fun x => (A s).symm_apply_apply x
  have hden : HolLinear (H := H) (fun s => blockDenominator (Z s) (A s).symm.toLinearMap)
      Set.univ :=
    (holLinear_quotientMap hZ).comp (hAi.comp (holLinear_const _ _))
  exact hden.inverse rfl fun s _ => LinearMap.ext fun w =>
    (LinearEquiv.ofBijective _ (hd s)).symm_apply_apply w

end N13

section N14
variable {n : ℕ}

/-- The pairing `(v, w) ↦ vᵀ H w̄`, linear in its first argument. -/
def firstLinearPairing (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) : ℂ :=
  dotProduct v (H.mulVec (star w))

/-- The positive index of `H`: the largest dimension of a subspace on which the real part of the
pairing is positive definite. -/
def positiveIndex (H : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  sSup {d : ℕ | ∃ P : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ P = d ∧
    ∀ v ∈ P, v ≠ 0 → 0 < (firstLinearPairing H v v).re}

/-- The negative index of `H`, the positive index of `-H`. -/
def negativeIndex (H : Matrix (Fin n) (Fin n) ℂ) : ℕ := positiveIndex (-H)

/-- The inertia (signature) of `H`: positive, then negative index. -/
def inertia (H : Matrix (Fin n) (Fin n) ℂ) : ℕ × ℕ := (positiveIndex H, negativeIndex H)

/-- A real matrix commutes with complex conjugation. -/
theorem real_change_conjugation (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) :
    star ((M.map Complex.ofReal).mulVec x) = (M.map Complex.ofReal).mulVec (star x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem ofReal_det_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    (M.map Complex.ofReal).det ≠ 0 := by
  have := Complex.ofRealHom.map_det M
  rw [show Complex.ofRealHom.mapMatrix M = M.map Complex.ofReal from rfl] at this
  rw [← this]
  simpa using hM

/-- The linear automorphism of `ℂⁿ` given by an invertible real matrix. -/
private def realChangeEquiv (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (M.map Complex.ofReal).toLin'
    ⟨Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (ofReal_det_ne_zero hM))),
      Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (ofReal_det_ne_zero hM)))⟩

private theorem realChangeEquiv_apply (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (v : Fin n → ℂ) : realChangeEquiv M hM v = (M.map Complex.ofReal).mulVec v := rfl

/-- The positive index is invariant under a linear change identifying the two pairings. -/
private theorem positiveIndex_congr {H₁ H₂ : Matrix (Fin n) (Fin n) ℂ}
    (T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hT : ∀ v, firstLinearPairing H₁ v v = firstLinearPairing H₂ (T v) (T v)) :
    positiveIndex H₁ = positiveIndex H₂ := by
  unfold positiveIndex
  congr 1
  ext d
  constructor
  · rintro ⟨P, hd, hpos⟩
    refine ⟨P.map T.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hne
    rw [LinearEquiv.coe_coe, ← hT]
    exact hpos v hv fun h => hne (by simp [h])
  · rintro ⟨P, hd, hpos⟩
    refine ⟨P.map T.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hne
    rw [LinearEquiv.coe_coe, hT, LinearEquiv.apply_symm_apply]
    exact hpos v hv fun h => hne (by simp [h])

private theorem map_ofReal_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem mulVec_triple (A B C : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (A * B * C).mulVec v = A.mulVec (B.mulVec (C.mulVec v)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The congruence pairing `vᵀ (Mᵀ H M) v̄` of a real `M` is `(Mv)ᵀ H (Mv)‾`. -/
private theorem firstLinearPairing_real_congr (H : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) :
    firstLinearPairing ((M.map Complex.ofReal).transpose * H * M.map Complex.ofReal) v v =
      firstLinearPairing H ((M.map Complex.ofReal).mulVec v) ((M.map Complex.ofReal).mulVec v) := by
  unfold firstLinearPairing
  rw [mulVec_triple, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    real_change_conjugation]

/-- Real transversality `P ∩ P̄ = 0` is preserved by an invertible real change. -/
theorem real_change_transversality (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (P : Submodule ℂ (Fin n → ℂ)) :
    (∀ x ∈ P, star x ∈ P → x = 0) ↔
    (∀ x ∈ P.map (M.map Complex.ofReal).toLin',
      star x ∈ P.map (M.map Complex.ofReal).toLin' → x = 0) := by
  let T := realChangeEquiv M hM
  have hmem : ∀ y, y ∈ P.map (M.map Complex.ofReal).toLin' ↔ T.symm y ∈ P := by
    intro y
    rw [show (M.map Complex.ofReal).toLin' = T.toLinearMap from rfl,
      Submodule.map_equiv_eq_comap_symm]
    rfl
  have hstar : ∀ y, T.symm (star y) = star (T.symm y) := by
    intro y
    rw [LinearEquiv.symm_apply_eq, realChangeEquiv_apply, ← real_change_conjugation,
      ← realChangeEquiv_apply M hM, LinearEquiv.apply_symm_apply]
  constructor
  · intro h x hx hsx
    rw [hmem] at hx hsx
    rw [hstar] at hsx
    have := h _ hx hsx
    simpa using congrArg T this
  · intro h x hx hsx
    have h1 : T x ∈ P.map (M.map Complex.ofReal).toLin' := by rw [hmem]; simpa using hx
    have h2 : star (T x) ∈ P.map (M.map Complex.ofReal).toLin' := by
      rw [hmem, hstar]; simpa using hsx
    simpa using h _ h1 h2

/-- The bilinear pairing of the transported matrix `Mᵀ K M` is the pairing of `K` after `M`. -/
theorem transported_pairing (K M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℂ) :
    dotProduct x (((M.transpose*K*M).map Complex.ofReal).mulVec y) =
      dotProduct ((M.map Complex.ofReal).mulVec x)
        ((K.map Complex.ofReal).mulVec ((M.map Complex.ofReal).mulVec y)) := by
  rw [map_ofReal_mul, map_ofReal_mul, Matrix.transpose_map, mulVec_triple,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Inertia is invariant under real congruence, and reverses under negation. -/
theorem real_change_inertia (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    inertia ((M.map Complex.ofReal).transpose*H*M.map Complex.ofReal) = inertia H ∧
    inertia (-((M.map Complex.ofReal).transpose*H*M.map Complex.ofReal)) = (inertia H).swap := by
  have hpos : ∀ H' : Matrix (Fin n) (Fin n) ℂ,
      positiveIndex ((M.map Complex.ofReal).transpose * H' * M.map Complex.ofReal) =
        positiveIndex H' := fun H' =>
    positiveIndex_congr (realChangeEquiv M hM) fun v => firstLinearPairing_real_congr H' M v
  have h1 : inertia ((M.map Complex.ofReal).transpose*H*M.map Complex.ofReal) = inertia H := by
    unfold inertia negativeIndex
    rw [hpos, ← hpos (-H), Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨h1, ?_⟩
  rw [← h1]
  unfold inertia negativeIndex
  rw [neg_neg]
  rfl

/-- Isotropy for the transported form `Mᵀ K M` is isotropy of the image for `K`. -/
theorem transported_isotropy (K M : Matrix (Fin n) (Fin n) ℝ)
    (P : Submodule ℂ (Fin n → ℂ)) :
    (∀ x ∈ P, ∀ y ∈ P, dotProduct x (((M.transpose*K*M).map Complex.ofReal).mulVec y) = 0) ↔
    (∀ x ∈ P.map (M.map Complex.ofReal).toLin',
      ∀ y ∈ P.map (M.map Complex.ofReal).toLin',
        dotProduct x ((K.map Complex.ofReal).mulVec y) = 0) := by
  simp only [transported_pairing, Submodule.mem_map, Matrix.toLin'_apply, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

end N14

section N15
variable {E : Type u} [AddCommGroup E] [Module ℂ E]

/-- A subspace is isotropic for a bilinear form when the form vanishes on it. -/
def IsIsotropic (Q : LinearMap.BilinForm ℂ E) (P : Submodule ℂ E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Q x y = 0

/-- A subspace is Lagrangian when it is its own orthogonal. -/
def IsLagrangian (Q : LinearMap.BilinForm ℂ E) (P : Submodule ℂ E) : Prop :=
  ∀ x : E, (∀ y ∈ P, Q x y = 0) ↔ x ∈ P

/-- For a nondegenerate alternating form, a half-dimensional subspace is isotropic exactly when
it is Lagrangian. -/
theorem isotropic_half_dim [FiniteDimensional ℂ E] (Q : LinearMap.BilinForm ℂ E)
    (hQ : Q.IsAlt) (hn : Q.Nondegenerate) (P : Submodule ℂ E)
    (hd : 2 * Module.finrank ℂ P = Module.finrank ℂ E) :
    IsIsotropic Q P ↔ IsLagrangian Q P := by
  constructor
  · intro hiso
    have hle : P ≤ Q.orthogonal P := fun x hx y hy => hiso y hy x hx
    have heq : Q.orthogonal P = P := (Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.BilinForm.finrank_orthogonal hn]; omega)).symm
    intro x
    constructor
    · intro hx
      rw [← heq]
      exact fun y hy => hQ.isRefl _ _ (hx y hy)
    · intro hx y hy
      exact hiso x hx y hy
  · intro hlag x hx y hy
    exact (hlag x).2 hx y hy

variable {n : ℕ}

/-- The column frame `(1, -Z)` as a matrix. -/
def graphMatrix (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ :=
  Matrix.fromRows 1 (-Z)

/-- The quotient matrix `[Z, 1]`. -/
def quotientMatrix (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromCols Z 1

/-- The isotropy equations of the graph and row frames for block forms. -/
theorem isotropic_block_equations (Z K₁₁ K₁₂ K₂₂ B₁₁ B₁₂ B₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    (graphMatrix Z).transpose * Matrix.fromBlocks K₁₁ K₁₂ (-K₁₂.transpose) K₂₂ * graphMatrix Z =
      K₁₁ - K₁₂*Z + Z.transpose*K₁₂.transpose + Z.transpose*K₂₂*Z ∧
    quotientMatrix Z * Matrix.fromBlocks B₁₁ B₁₂ (-B₁₂.transpose) B₂₂ * (quotientMatrix Z).transpose =
      Z*B₁₁*Z.transpose + Z*B₁₂ - B₁₂.transpose*Z.transpose + B₂₂ := by
  refine ⟨?_, ?_⟩
  · rw [graphMatrix, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mul, Matrix.mul_assoc]
    abel
  · rw [quotientMatrix, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.add_mul, Matrix.mul_assoc]
    abel

omit [AddCommGroup E] [Module ℂ E] in
/-- The bilinear pairing `(Ax)ᵀ K (Ay)` vanishes identically exactly when `Aᵀ K A = 0`. -/
private theorem frame_pairing_zero_iff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (K : Matrix I I ℂ) :
    (∀ x y : J → ℂ, dotProduct (A.mulVec x) (K.mulVec (A.mulVec y)) = 0) ↔
      A.transpose * K * A = 0 := by
  have key : ∀ x y : J → ℂ, dotProduct (A.mulVec x) (K.mulVec (A.mulVec y)) =
      dotProduct x ((A.transpose * K * A).mulVec y) := by
    intro x y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x A.transpose,
      Matrix.vecMul_transpose]
  simp only [key]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using this
  · intro h x y
    simp [h]

/-- Isotropy of the graph plane in matrix form. -/
theorem graph_isotropic_matrix (Z : Matrix (Fin n) (Fin n) ℂ)
    (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    (∀ x y : Fin n → ℂ,
      dotProduct ((graphMatrix Z).mulVec x) (K.mulVec ((graphMatrix Z).mulVec y)) = 0) ↔
      (graphMatrix Z).transpose*K*graphMatrix Z = 0 :=
  frame_pairing_zero_iff _ _

/-- Isotropy of the row plane in matrix form. -/
theorem row_isotropic_matrix (Z : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    (∀ x y : Fin n → ℂ,
      dotProduct ((quotientMatrix Z).transpose.mulVec x)
        (B.mulVec ((quotientMatrix Z).transpose.mulVec y)) = 0) ↔
      quotientMatrix Z*B*(quotientMatrix Z).transpose = 0 := by
  rw [frame_pairing_zero_iff, Matrix.transpose_transpose]

end N15

section N16
variable {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The musical isomorphism `x ↦ Q(x, -)` of a nondegenerate bilinear form. -/
def musical [FiniteDimensional ℂ E] (Q : LinearMap.BilinForm ℂ E) (hn : Q.Nondegenerate) :
    E ≃ₗ[ℂ] Module.Dual ℂ E := Q.toDual hn

theorem musical_apply (Q : LinearMap.BilinForm ℂ E) (hn : Q.Nondegenerate) (x y : E) :
    musical Q hn x y = Q x y := LinearMap.BilinForm.toDual_def hn

/-- The musical isomorphism carries a Lagrangian subspace onto its annihilator. -/
theorem musical_lagrangian (Q : LinearMap.BilinForm ℂ E) (hn : Q.Nondegenerate)
    (hQ : Q.IsAlt) (P : Submodule ℂ E) (hP : IsLagrangian Q P) :
    P.map (musical Q hn).toLinearMap = P.dualAnnihilator := by
  ext ell
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨x, hx, rfl⟩ y hy
    rw [musical_apply]
    exact (hP x).2 hx y hy
  · intro hell
    refine ⟨(musical Q hn).symm ell, (hP _).1 fun y hy => ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [← musical_apply Q hn, LinearEquiv.apply_symm_apply]
    exact hell y hy

/-- If a form `B` on the dual satisfies `B(x♭, y♭) = k Q(x, y)` with `k ≠ 0`, then a subspace is
Lagrangian for `Q` exactly when its annihilator is Lagrangian for `B`. -/
theorem scaled_dual_lagrangian (Q : LinearMap.BilinForm ℂ E) (hn : Q.Nondegenerate)
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ E)) (hQ : Q.IsAlt) (hB : B.IsAlt)
    (k : ℂ) (hk : k ≠ 0) (hscale : ∀ x y, B (musical Q hn x) (musical Q hn y) = k*Q x y)
    (P : Submodule ℂ E) : IsLagrangian Q P ↔ IsLagrangian B P.dualAnnihilator := by
  let μ := musical Q hn
  have hann : ∀ x, μ x ∈ P.dualAnnihilator ↔ x ∈ Q.orthogonal P := by
    intro x
    rw [Submodule.mem_dualAnnihilator, LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h y hy => hQ.isRefl _ _ (by rw [← musical_apply Q hn]; exact h y hy),
      fun h y hy => by rw [musical_apply]; exact hQ.isRefl _ _ (h y hy)⟩
  -- the `B`-orthogonality condition at `μ x` is `Q`-orthogonality to `Q.orthogonal P`
  have hcond : ∀ x, (∀ ν ∈ P.dualAnnihilator, B (μ x) ν = 0) ↔
      ∀ y ∈ Q.orthogonal P, Q x y = 0 := by
    intro x
    constructor
    · intro h y hy
      have := h (μ y) ((hann y).2 hy)
      rw [hscale] at this
      exact (mul_eq_zero.1 this).resolve_left hk
    · intro h ν hν
      have hν' : μ (μ.symm ν) ∈ P.dualAnnihilator := by rwa [LinearEquiv.apply_symm_apply]
      rw [← LinearEquiv.apply_symm_apply μ ν, hscale, h _ ((hann _).1 hν'), mul_zero]
  have hlagB : IsLagrangian B P.dualAnnihilator ↔
      ∀ x, (∀ y ∈ Q.orthogonal P, Q x y = 0) ↔ x ∈ Q.orthogonal P := by
    constructor
    · intro h x
      rw [← hcond, h, hann]
    · intro h ell
      rw [← LinearEquiv.apply_symm_apply μ ell, hcond, h, hann]
  have hlagQ : ∀ R : Submodule ℂ E, IsLagrangian Q R ↔ Q.orthogonal R = R := by
    intro R
    constructor
    · intro h
      ext x
      rw [LinearMap.BilinForm.mem_orthogonal_iff, ← h x]
      exact ⟨fun hx y hy => hQ.isRefl _ _ (hx y hy), fun hx y hy => hQ.isRefl _ _ (hx y hy)⟩
    · intro h x
      conv_rhs => rw [← h]
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      exact ⟨fun hx y hy => hQ.isRefl _ _ (hx y hy), fun hx y hy => hQ.isRefl _ _ (hx y hy)⟩
  rw [hlagB]
  change IsLagrangian Q P ↔ IsLagrangian Q (Q.orthogonal P)
  rw [hlagQ, hlagQ, LinearMap.BilinForm.orthogonal_orthogonal hn hQ.isRefl]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The matrix identity `(-K)ᵀ (-k K⁻¹) (-K) = k K` for an invertible alternating matrix. -/
theorem musical_matrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K.transpose = -K) (hi : IsUnit K.det) (k : ℂ) :
    (-K).transpose * (-k • K⁻¹) * (-K) = k • K := by
  rw [Matrix.transpose_neg, hK, neg_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hi,
    Matrix.one_mul, smul_neg, neg_smul, neg_neg]

/-- In a basis and its dual basis, the musical isomorphism of an alternating form has matrix
`-(Q(bᵢ, bⱼ))`. -/
theorem musical_toMatrix {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (Q : LinearMap.BilinForm ℂ E) (hn : Q.Nondegenerate) (hQ : Q.IsAlt) :
    LinearMap.toMatrix b b.dualBasis (musical Q hn).toLinearMap =
      -(fun i j => Q (b i) (b j)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, LinearEquiv.coe_coe, musical_apply,
    ← hQ.neg_eq]
  rfl

end N16

section N17
variable {n : ℕ}

/-- Complex column vectors. -/
abbrev CVector (n : ℕ) := Fin n → ℂ
/-- Real column vectors. -/
abbrev RVector (n : ℕ) := Fin n → ℝ

/-- The kernel plane of a square complex matrix. -/
def matrixKernel (Z : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (CVector n × CVector n) :=
  kernelPlane Z.toLin'

/-- The row plane of a square complex matrix. -/
def matrixRow (Z : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Module.Dual ℂ (CVector n × CVector n)) :=
  rowPlane Z.toLin'

/-- The quotient map `[Z, 1]` restricted to real vectors. -/
def realQuotient (Z : Matrix (Fin n) (Fin n) ℂ) (x : RVector n × RVector n) : CVector n :=
  Z.mulVec (fun j => (x.1 j : ℂ)) + (fun j => (x.2 j : ℂ))

private theorem matrixKernel_eq (Z : Matrix (Fin n) (Fin n) ℂ) :
    matrixKernel Z = ComplexGeometry.originalGraphPlane Z := by
  ext x
  rw [matrixKernel, mem_kernelPlane_iff, ComplexGeometry.originalGraphPlane_mem,
    Matrix.toLin'_apply]

private theorem star_mulVec_star (Z : Matrix (Fin n) (Fin n) ℂ) (v : CVector n) :
    star (Z.mulVec (star v)) = (Z.map star).mulVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Two half-dimensional subspaces are complements exactly when their annihilators are. -/
private theorem isCompl_dualAnnihilator_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P Q : Submodule ℂ E)
    (hd : Module.finrank ℂ P + Module.finrank ℂ Q = Module.finrank ℂ E) :
    IsCompl P.dualAnnihilator Q.dualAnnihilator ↔ IsCompl P Q := by
  refine ⟨fun h => ?_, Subspace.isCompl_dualAnnihilator⟩
  have hsup : P ⊔ Q = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.dualAnnihilator_sup_eq]
    exact disjoint_iff.1 h.disjoint
  refine ⟨?_, codisjoint_iff.2 hsup⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hsup, finrank_top, hd] at h1
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

/-- The four equivalent real-transversality tests: `P_Z ∩ P̄_Z = 0`, `L_Z ∩ L̄_Z = 0`, and
bijectivity of `[Z, 1]` on real vectors are each equivalent to `det Im Z ≠ 0`. -/
theorem real_transversality (Z : Matrix (Fin n) (Fin n) ℂ) :
    (IsCompl (matrixKernel Z) (matrixKernel (Z.map star)) ↔ (Z.map Complex.im).det ≠ 0) ∧
    (IsCompl (matrixRow Z) (matrixRow (Z.map star)) ↔ (Z.map Complex.im).det ≠ 0) ∧
    (Function.Bijective (realQuotient Z) ↔ (Z.map Complex.im).det ≠ 0) := by
  have h1 : IsCompl (matrixKernel Z) (matrixKernel (Z.map star)) ↔
      (Z.map Complex.im).det ≠ 0 := by
    rw [matrixKernel_eq, matrixKernel_eq,
      show Z.map star = Z.map (starRingEnd ℂ) from rfl,
      ← ComplexGeometry.originalGraphPlane_conjugate,
      ComplexGeometry.originalGraphPlane_transverse_iff, isUnit_iff_ne_zero]
  refine ⟨h1, ?_, ?_⟩
  · rw [matrixRow, matrixRow, ← annihilator_graph, ← annihilator_graph,
      isCompl_dualAnnihilator_iff]
    · exact h1
    · rw [(plane_finranks _).1, (plane_finranks _).1, Module.finrank_prod]
  · exact (ComplexGeometry.realGraphPeriod_bijective_iff Z).trans isUnit_iff_ne_zero

/-- Conjugating a vector of a kernel plane gives a vector of the conjugate kernel plane. -/
theorem conjugate_graph_mem (Z : Matrix (Fin n) (Fin n) ℂ) (x : CVector n × CVector n) :
    (Prod.map (fun v => star v) (fun v => star v) x) ∈ matrixKernel Z ↔
      x ∈ matrixKernel (Z.map star) := by
  rw [matrixKernel, matrixKernel, mem_kernelPlane_iff, mem_kernelPlane_iff, Matrix.toLin'_apply,
    Matrix.toLin'_apply]
  simp only [Prod.map_fst, Prod.map_snd]
  constructor
  · intro h
    have := congrArg star h
    rwa [star_star, star_neg, star_mulVec_star] at this
  · intro h
    rw [h, star_neg, ← star_mulVec_star, star_star]

end N17

section N18
variable {n : ℕ}

/-- The explicit inverse `u = Y⁻¹ Im v`, `w = Re v - X Y⁻¹ Im v` of the real quotient map. -/
def realQuotientInverse (Z : Matrix (Fin n) (Fin n) ℂ) (v : CVector n) : RVector n × RVector n :=
  ((Z.map Complex.im)⁻¹.mulVec (fun j => (v j).im),
    (fun j => (v j).re) - (Z.map Complex.re).mulVec ((Z.map Complex.im)⁻¹.mulVec (fun j => (v j).im)))

/-- On `det Y ≠ 0` the explicit formula inverts the real quotient map. -/
theorem realQuotient_inverse (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) :
    Function.LeftInverse (realQuotientInverse Z) (realQuotient Z) ∧
    Function.RightInverse (realQuotientInverse Z) (realQuotient Z) :=
  ⟨ComplexGeometry.realGraphInverse_left Z (isUnit_iff_ne_zero.2 h),
    ComplexGeometry.realGraphInverse_right Z (isUnit_iff_ne_zero.2 h)⟩

/-- The determinant of a real matrix family with smooth entries is smooth. -/
private theorem contDiffOn_det_real {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {M : X → Matrix ι ι ℝ} {t : Set X}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) t) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) t := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

/-- Cramer's rule: on the invertible locus the inverse of a smooth real matrix family has smooth
entries. -/
private theorem contDiffOn_inv_real {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {M : X → Matrix ι ι ℝ} {t : Set X}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) t) (hd : ∀ x ∈ t, (M x).det ≠ 0)
    (i j : ι) : ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine ((contDiffOn_det_real hM).inv hd).mul (contDiffOn_det_real fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hM k l

private theorem contDiff_im_entry (a b : Fin n) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℂ => (M a b).im) :=
  Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ b).comp (contDiff_apply ℝ (Fin n → ℂ) a))

private theorem contDiff_re_entry (a b : Fin n) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℂ => (M a b).re) :=
  Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ b).comp (contDiff_apply ℝ (Fin n → ℂ) a))

/-- The real quotient inverse is smooth in `(Z, v)` on `det Y ≠ 0`. -/
theorem realQuotientInverse_smooth : ContDiffOn ℝ ∞
    (fun p : Matrix (Fin n) (Fin n) ℂ × CVector n => realQuotientInverse p.1 p.2)
    {p | (p.1.map Complex.im).det ≠ 0} := by
  have hY : ∀ a b, ContDiffOn ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℂ × CVector n => p.1.map Complex.im a b)
      {p | (p.1.map Complex.im).det ≠ 0} :=
    fun a b => ((contDiff_im_entry a b).comp contDiff_fst).contDiffOn
  have hYi := contDiffOn_inv_real hY fun p hp => hp
  have hv : ∀ j, ContDiffOn ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℂ × CVector n => (p.2 j).im)
      {p | (p.1.map Complex.im).det ≠ 0} :=
    fun j => (Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ j).comp contDiff_snd)).contDiffOn
  have hu : ∀ i, ContDiffOn ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℂ × CVector n =>
        ((p.1.map Complex.im)⁻¹.mulVec (fun j => (p.2 j).im)) i)
      {p | (p.1.map Complex.im).det ≠ 0} := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => (hYi i j).mul (hv j)
  refine ContDiffOn.prodMk (contDiffOn_pi.2 hu) (contDiffOn_pi.2 fun i => ?_)
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
  refine ContDiffOn.sub (Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ i).comp
    contDiff_snd)).contDiffOn (ContDiffOn.sum fun j _ => ?_)
  exact (((contDiff_re_entry i j).comp contDiff_fst).contDiffOn).mul (hu j)

end N18

section N19

/-- The grouped real coordinate order `(Re v₁, …, Re vₙ, Im v₁, …, Im vₙ)`. -/
def groupedOrder (n : ℕ) : Fin (2*n) ≃ (Fin n ⊕ Fin n) :=
  (finCongr (show 2*n = n+n by omega)).trans finSumFinEquiv.symm

/-- The unshuffle permutation `2i ↦ i`, `2i + 1 ↦ n + i` of `Fin (2n)`. -/
private def unshuffle (n : ℕ) : Equiv.Perm (Fin (2*n)) where
  toFun k := if k.val % 2 = 0 then ⟨k.val / 2, by omega⟩ else ⟨n + k.val / 2, by omega⟩
  invFun j := if h : j.val < n then ⟨2 * j.val, by omega⟩ else ⟨2 * (j.val - n) + 1, by omega⟩
  left_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, if_true]
      rw [dif_pos (show k.val / 2 < n by omega)]
      ext; simp only; omega
    · simp only [h, if_false]
      rw [dif_neg (show ¬ n + k.val / 2 < n by omega)]
      ext; simp only; omega
  right_inv j := by
    by_cases h : j.val < n
    · simp only [h, dif_pos]
      rw [if_pos (show 2 * j.val % 2 = 0 by omega)]
      ext; simp only; omega
    · simp only [h, dif_neg, not_false_eq_true]
      rw [if_neg (show ¬ (2 * (j.val - n) + 1) % 2 = 0 by omega)]
      ext; simp only; omega

private theorem unshuffle_val (n : ℕ) (k : Fin (2*n)) :
    (unshuffle n k).val = if k.val % 2 = 0 then k.val / 2 else n + k.val / 2 := by
  change (if k.val % 2 = 0 then (⟨k.val / 2, _⟩ : Fin (2*n)) else ⟨n + k.val / 2, _⟩).val = _
  split_ifs <;> rfl

private theorem cycleRange_val {N : ℕ} [NeZero N] (i j : Fin N) :
    (Fin.cycleRange i j).val = if j.val < i.val then j.val + 1 else if j.val = i.val then 0
      else j.val := by
  rcases lt_trichotomy j i with h | h | h
  · have h' : j.val + 1 < N := by have := Fin.lt_def.1 h; have := i.2; omega
    rw [Fin.cycleRange_of_lt h, if_pos (Fin.lt_def.1 h), Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, Nat.mod_eq_of_lt h']
  · rw [Fin.cycleRange_of_eq h, if_neg (by rw [h]; exact lt_irrefl _), if_pos (by rw [h])]
    rfl
  · rw [Fin.cycleRange_of_gt h, if_neg (by have := Fin.lt_def.1 h; omega),
      if_neg (by have := Fin.lt_def.1 h; omega)]

/-- The sign of the unshuffle permutation is `(-1)^(n(n-1)/2)`. -/
private theorem sign_unshuffle (n : ℕ) :
    Equiv.Perm.sign (unshuffle n) = (-1) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    rw [show unshuffle 0 = 1 from Equiv.ext fun k => absurd k.2 (by omega)]
    simp
  | succ n ih =>
    have : NeZero (2 * (n + 1)) := ⟨by omega⟩
    let e : (Fin (2*n) ⊕ Fin 2) ≃ Fin (2*(n+1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    let ext : Equiv.Perm (Fin (2*(n+1))) := e.permCongr ((unshuffle n).sumCongr 1)
    have hext : ∀ k : Fin (2*(n+1)), (ext k).val =
        if k.val < 2*n then (if k.val % 2 = 0 then k.val / 2 else n + k.val / 2) else k.val := by
      intro k
      by_cases hk : k.val < 2*n
      · have hk' : e.symm k = Sum.inl ⟨k.val, hk⟩ := by
          rw [Equiv.symm_apply_eq]
          ext; rfl
        simp only [ext, Equiv.permCongr_apply, hk', Equiv.Perm.sumCongr_apply, Sum.map_inl,
          if_pos hk]
        rw [← unshuffle_val n ⟨k.val, hk⟩]
        rfl
      · have he : ∀ y : Fin 2, (e (Sum.inr y)).val = 2*n + y.val := by
          intro y
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
          rw [finSumFinEquiv_apply_right]
          rfl
        have hk' : e.symm k = Sum.inr ⟨k.val - 2*n, by omega⟩ := by
          rw [Equiv.symm_apply_eq]
          ext; rw [he]; simp only; omega
        simp only [ext, Equiv.permCongr_apply, hk', Equiv.Perm.sumCongr_apply, Sum.map_inr,
          Equiv.Perm.coe_one, id, if_neg hk]
        rw [he]
        simp only
        omega
    have key : Fin.cycleRange ⟨n, by omega⟩ * unshuffle (n+1) =
        Fin.cycleRange ⟨2*n, by omega⟩ * ext := by
      ext k
      have hk := k.2
      rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        cycleRange_val, cycleRange_val, unshuffle_val, hext]
      dsimp only
      split_ifs <;> omega
    have hs := congrArg Equiv.Perm.sign key
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Fin.sign_cycleRange, Fin.sign_cycleRange,
      Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one, ih] at hs
    simp only at hs
    rw [Nat.triangle_succ, pow_add]
    have h2 : ((-1 : ℤˣ) ^ (2 * n)) = 1 := by rw [pow_mul]; simp
    rw [h2, one_mul] at hs
    calc Equiv.Perm.sign (unshuffle (n+1))
        = (-1) ^ n * ((-1) ^ n * Equiv.Perm.sign (unshuffle (n+1))) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
      _ = _ := by rw [hs, mul_comm]

/-- The interleaved real coordinate order `(Re v₁, Im v₁, …, Re vₙ, Im vₙ)`. -/
def interleave (n : ℕ) : Fin (2*n) ≃ (Fin n ⊕ Fin n) := (unshuffle n).trans (groupedOrder n)

theorem interleave_apply (n : ℕ) (i : Fin n) :
    interleave n ⟨2*i.val, by omega⟩ = Sum.inl i ∧
    interleave n ⟨2*i.val+1, by omega⟩ = Sum.inr i := by
  refine ⟨?_, ?_⟩
  · have h : unshuffle n ⟨2*i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
      ext; rw [unshuffle_val]; simp only; split_ifs <;> omega
    simp only [interleave, Equiv.trans_apply, h, groupedOrder]
    rw [show (finCongr (show 2*n = n+n by omega)) ⟨i.val, _⟩ = Fin.castAdd n i from rfl,
      finSumFinEquiv_symm_apply_castAdd]
  · have h : unshuffle n ⟨2*i.val+1, by omega⟩ = ⟨n + i.val, by omega⟩ := by
      ext; rw [unshuffle_val]; simp only; split_ifs <;> omega
    simp only [interleave, Equiv.trans_apply, h, groupedOrder]
    rw [show (finCongr (show 2*n = n+n by omega)) ⟨n + i.val, _⟩ = Fin.natAdd n i from rfl,
      finSumFinEquiv_symm_apply_natAdd]

/-- The real matrix `[[X, 1], [Y, 0]]` of the real quotient map has determinant `(-1)ⁿ det Y` in
grouped order and `(-1)^(n(n+1)/2) det Y` in interleaved output order. -/
theorem real_determinant_orders {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks X 1 Y 0).det = (-1 : ℝ)^n * Y.det ∧
    (Matrix.reindex (interleave n).symm (groupedOrder n).symm
      (Matrix.fromBlocks X 1 Y 0)).det = (-1 : ℝ)^(n*(n+1)/2) * Y.det := by
  have hS : (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det =
      (-1) ^ n := by
    have hf : (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1 *
          Matrix.fromBlocks (-1) 0 0 1 := by
      simp only [Matrix.fromBlocks_multiply]
      congr 1 <;> simp
    rw [hf]
    simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    ring
  have h1 : (Matrix.fromBlocks X 1 Y 0).det = (-1 : ℝ)^n * Y.det := by
    have hf : Matrix.fromBlocks X 1 Y 0 =
        Matrix.fromBlocks 1 X 0 Y * Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 1 0 := by
      simp [Matrix.fromBlocks_multiply]
    rw [hf, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, hS, Matrix.det_one]
    ring
  refine ⟨h1, ?_⟩
  have hsub : Matrix.reindex (interleave n).symm (groupedOrder n).symm (Matrix.fromBlocks X 1 Y 0) =
      ((Matrix.fromBlocks X 1 Y 0).submatrix (groupedOrder n) (groupedOrder n)).submatrix
        (unshuffle n) id := by
    rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]
    rfl
  rw [hsub, Matrix.det_permute, Matrix.det_submatrix_equiv_self, h1, sign_unshuffle]
  have : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    have := Nat.triangle_succ n
    rw [Nat.add_sub_cancel, mul_comm] at this
    exact this
  rw [this, pow_add]
  push_cast
  ring

end N19

section N20
variable {n : ℕ}

/-- The real complex structure `J = Π_ℝ⁻¹ i Π_ℝ` of a real-transverse graph `Z = X + iY`, in the
block form `[[Y⁻¹X, Y⁻¹], [-Y - XY⁻¹X, -XY⁻¹]]`. -/
def graphComplexStructure (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let X := Z.map Complex.re
  let Y := Z.map Complex.im
  Matrix.fromBlocks (Y⁻¹*X) Y⁻¹ (-Y-X*Y⁻¹*X) (-X*Y⁻¹)

/-- `J² = -1`. -/
theorem graphComplexStructure_square (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) :
    graphComplexStructure Z * graphComplexStructure Z = -1 := by
  set X := Z.map Complex.re
  set Y := Z.map Complex.im
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.2 h
  have h1 : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h1' : ∀ B : Matrix (Fin n) (Fin n) ℝ, Y⁻¹ * (Y * B) = B := fun B => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' : ∀ B : Matrix (Fin n) (Fin n) ℝ, Y * (Y⁻¹ * B) = B := fun B => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  show Matrix.fromBlocks (Y⁻¹*X) Y⁻¹ (-Y-X*Y⁻¹*X) (-X*Y⁻¹) *
    Matrix.fromBlocks (Y⁻¹*X) Y⁻¹ (-Y-X*Y⁻¹*X) (-X*Y⁻¹) = -1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h1,
    h2, h2', Matrix.mul_one, neg_zero, sub_eq_add_neg, neg_neg] <;> abel

private theorem map_ofReal_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
  Matrix.map_sub _ (fun a b => Complex.ofReal_sub a b) A B

private theorem map_ofReal_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (-A).map Complex.ofReal = -A.map Complex.ofReal :=
  Matrix.map_neg _ (fun a => Complex.ofReal_neg a) A

private theorem map_ofReal_inv {Y : Matrix (Fin n) (Fin n) ℝ} (h : Y.det ≠ 0) :
    Y⁻¹.map Complex.ofReal = (Y.map Complex.ofReal)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← map_ofReal_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.map_one _
    Complex.ofReal_zero Complex.ofReal_one]

private theorem graph_re_im (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z = (Z.map Complex.re).map Complex.ofReal + Complex.I • (Z.map Complex.im).map Complex.ofReal := by
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

/-- The complexified structure in complex blocks. -/
private theorem graphComplexStructure_map (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) :
    (graphComplexStructure Z).map Complex.ofReal =
      Matrix.fromBlocks
        (((Z.map Complex.im).map Complex.ofReal)⁻¹ * (Z.map Complex.re).map Complex.ofReal)
        ((Z.map Complex.im).map Complex.ofReal)⁻¹
        (-(Z.map Complex.im).map Complex.ofReal - (Z.map Complex.re).map Complex.ofReal *
          ((Z.map Complex.im).map Complex.ofReal)⁻¹ * (Z.map Complex.re).map Complex.ofReal)
        (-(Z.map Complex.re).map Complex.ofReal * ((Z.map Complex.im).map Complex.ofReal)⁻¹) := by
  simp only [graphComplexStructure, Matrix.fromBlocks_map, map_ofReal_mul, map_ofReal_sub,
    map_ofReal_neg, map_ofReal_inv h]

/-- The four square block identities behind `J_ℂ G_Z = -i G_Z` and `Π_Z J_ℂ = i Π_Z`. -/
private theorem graph_block_identities (Xc Yc : Matrix (Fin n) (Fin n) ℂ) (hYc : Yc.det ≠ 0) :
    Yc⁻¹*Xc - Yc⁻¹ * (Xc + Complex.I • Yc) = -Complex.I • 1 ∧
    (-Yc-Xc*Yc⁻¹*Xc) - (-Xc*Yc⁻¹) * (Xc + Complex.I • Yc) = -Complex.I • -(Xc + Complex.I • Yc) ∧
    (Xc + Complex.I • Yc) * (Yc⁻¹*Xc) + (-Yc-Xc*Yc⁻¹*Xc) = Complex.I • (Xc + Complex.I • Yc) ∧
    (Xc + Complex.I • Yc) * Yc⁻¹ + (-Xc*Yc⁻¹) = Complex.I • 1 := by
  have hu : IsUnit Yc.det := isUnit_iff_ne_zero.2 hYc
  have h1 : Yc⁻¹ * Yc = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : Yc * Yc⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2' : ∀ B : Matrix (Fin n) (Fin n) ℂ, Yc * (Yc⁻¹ * B) = B := fun B => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_smul,
    Matrix.smul_mul, h1, h2, h2', Matrix.mul_one, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
    smul_smul, Complex.I_mul_I, neg_add_rev] <;>
  (match_scalars <;> simp)

/-- The complexified structure acts by `-i` exactly on the kernel plane, and its transpose acts by
`+i` exactly on the row plane. -/
theorem graphComplexStructure_eigen (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) :
    (∀ x : Fin n ⊕ Fin n → ℂ,
      ((graphComplexStructure Z).map Complex.ofReal).mulVec x = -Complex.I • x ↔
        (quotientMatrix Z).mulVec x = 0) ∧
    (∀ ell : Fin n ⊕ Fin n → ℂ,
      ((graphComplexStructure Z).map Complex.ofReal).transpose.mulVec ell = Complex.I • ell ↔
        ∃ v : CVector n, ell = (quotientMatrix Z).transpose.mulVec v) := by
  rw [graphComplexStructure_map Z h]
  set Xc := (Z.map Complex.re).map Complex.ofReal
  set Yc := (Z.map Complex.im).map Complex.ofReal
  have hYc : Yc.det ≠ 0 := ofReal_det_ne_zero h
  have hu : IsUnit Yc.det := isUnit_iff_ne_zero.2 hYc
  have h2 : Yc * Yc⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hZ : Z = Xc + Complex.I • Yc := graph_re_im Z
  obtain ⟨b1, b2, b3, b4⟩ := graph_block_identities Xc Yc hYc
  rw [← hZ] at b1 b2 b3 b4
  refine ⟨fun x => ?_, fun ell => ?_⟩
  · rw [quotientMatrix, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.fromBlocks_mulVec,
      ← Sum.elim_comp_inl_inr (-Complex.I • x), Sum.elim_eq_iff]
    simp only [Function.comp_def, Pi.smul_apply]
    set x₁ : CVector n := fun i => x (Sum.inl i)
    set x₂ : CVector n := fun i => x (Sum.inr i)
    change (Yc⁻¹ * Xc).mulVec x₁ + Yc⁻¹.mulVec x₂ = -Complex.I • x₁ ∧
      (-Yc - Xc * Yc⁻¹ * Xc).mulVec x₁ + (-Xc * Yc⁻¹).mulVec x₂ = -Complex.I • x₂ ↔
      Z.mulVec x₁ + x₂ = 0
    constructor
    · rintro ⟨e1, -⟩
      have e1' := congrArg (fun v => Yc.mulVec v) e1
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h2,
        Matrix.one_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at e1'
      rw [hZ, Matrix.add_mulVec, Matrix.smul_mulVec]
      linear_combination (norm := module) e1'
    · intro hx
      have hx2 : x₂ = -Z.mulVec x₁ := eq_neg_of_add_eq_zero_right hx
      rw [hx2]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      refine ⟨?_, ?_⟩
      · rw [← sub_eq_add_neg, ← Matrix.sub_mulVec, b1, Matrix.smul_mulVec, Matrix.one_mulVec]
      · rw [← sub_eq_add_neg, ← Matrix.sub_mulVec, b2, Matrix.smul_mulVec,
          Matrix.neg_mulVec]
  · have h1 : Yc⁻¹ * Yc = 1 := Matrix.nonsing_inv_mul _ hu
    have hT : Yc.transpose * Yc⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    rw [quotientMatrix, Matrix.transpose_fromCols, Matrix.transpose_one,
      Matrix.fromBlocks_transpose]
    constructor
    · intro he
      have e2 := congrArg (fun f => f ∘ Sum.inr) he
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inr] at e2
      have e2' := congrArg (fun v => Yc.transpose.mulVec v) e2
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.transpose_mul,
        Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_neg,
        ← Matrix.mul_assoc, hT, Matrix.one_mul, Matrix.one_mulVec] at e2'
      refine ⟨ell ∘ Sum.inr, ?_⟩
      rw [Matrix.fromRows_mulVec, Matrix.one_mulVec]
      conv_lhs => rw [← Sum.elim_comp_inl_inr ell]
      rw [Sum.elim_eq_iff]
      refine ⟨?_, rfl⟩
      have hsm : Yc.transpose.mulVec ((Complex.I • ell) ∘ Sum.inr) =
          Complex.I • Yc.transpose.mulVec (ell ∘ Sum.inr) := by
        rw [← Matrix.mulVec_smul]; rfl
      rw [hsm] at e2'
      rw [hZ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec,
        Matrix.smul_mulVec]
      linear_combination (norm := module) e2'
    · rintro ⟨v, rfl⟩
      rw [Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
        ← Matrix.add_mulVec, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add,
        ← Matrix.transpose_add, b3, b4, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext (i | i) <;> simp

private theorem mulVec_star_ofReal {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℂ) :
    (M.map Complex.ofReal).mulVec (star x) = star ((M.map Complex.ofReal).mulVec x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem quotientMatrix_mulVec_elim (Z : Matrix (Fin n) (Fin n) ℂ) (a b : CVector n) :
    (quotientMatrix Z).mulVec (Sum.elim a b) = Z.mulVec a + b := by
  rw [quotientMatrix, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.one_mulVec]

/-- On `det Im Z ≠ 0` every vector is a sum of a vector of the kernel plane and of the conjugate
of one. -/
private theorem decompose_kernel_conj (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) (x : Fin n ⊕ Fin n → ℂ) :
    ∃ p q : Fin n ⊕ Fin n → ℂ, x = p + q ∧ (quotientMatrix Z).mulVec p = 0 ∧
      (quotientMatrix Z).mulVec (star q) = 0 := by
  obtain ⟨-, hcod⟩ := (real_transversality Z).1.2 h
  have hmem : (fun i => x (Sum.inl i), fun i => x (Sum.inr i)) ∈
      matrixKernel Z ⊔ matrixKernel (Z.map star) := by
    rw [codisjoint_iff.1 hcod]; trivial
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hmem
  refine ⟨Sum.elim p.1 p.2, Sum.elim q.1 q.2, ?_, ?_, ?_⟩
  · ext (i | i)
    · exact (congrArg (fun y => y.1 i) hpq).symm
    · exact (congrArg (fun y => y.2 i) hpq).symm
  · rw [quotientMatrix_mulVec_elim]
    have := (mem_kernelPlane_iff _ _).1 hp
    rw [Matrix.toLin'_apply] at this
    rw [this, add_neg_cancel]
  · have hq2 := (conjugate_graph_mem Z q).2 hq
    have hs : star (Sum.elim q.1 q.2) = Sum.elim (star q.1) (star q.2) := by
      ext (i | i) <;> rfl
    rw [hs, quotientMatrix_mulVec_elim]
    have := (mem_kernelPlane_iff _ _).1 hq2
    rw [Matrix.toLin'_apply] at this
    simp only [Prod.map_fst, Prod.map_snd] at this
    rw [this, add_neg_cancel]

/-- A real complex structure acting by `-i` on the kernel plane is the graph complex structure. -/
theorem graphComplexStructure_unique (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0)
    (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hJ : ∀ x : Fin n ⊕ Fin n → ℂ,
      (quotientMatrix Z).mulVec x = 0 → (J.map Complex.ofReal).mulVec x = -Complex.I • x) :
    J = graphComplexStructure Z := by
  have he := (graphComplexStructure_eigen Z h).1
  set D := (J - graphComplexStructure Z).map Complex.ofReal
  have hD : ∀ x, D.mulVec x = (J.map Complex.ofReal).mulVec x -
      ((graphComplexStructure Z).map Complex.ofReal).mulVec x := by
    intro x
    rw [← Matrix.sub_mulVec]
    congr 1
    ext i j
    simp [D]
  have hker : ∀ x, (quotientMatrix Z).mulVec x = 0 → D.mulVec x = 0 := by
    intro x hx
    rw [hD, hJ x hx, (he x).2 hx, sub_self]
  have hall : ∀ x, D.mulVec x = 0 := by
    intro x
    obtain ⟨p, q, hx, hp', hq'⟩ := decompose_kernel_conj Z h x
    have h2 : D.mulVec q = 0 := by
      have := hker _ hq'
      rw [mulVec_star_ofReal] at this
      simpa using congrArg star this
    rw [hx, Matrix.mulVec_add, hker _ hp', h2, add_zero]
  ext i j
  have h1 := congrFun (hall (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply, D, Matrix.map_apply,
    Matrix.sub_apply, Complex.ofReal_eq_zero] at h1
  exact sub_eq_zero.1 h1

/-- The graph complex structure depends smoothly on the real-transverse graph. -/
theorem graphComplexStructure_smooth : ContDiffOn ℝ ∞
    (graphComplexStructure (n := n)) {Z | (Z.map Complex.im).det ≠ 0} := by
  have hX : ∀ a b, ContDiffOn ℝ ∞ (fun Z : Matrix (Fin n) (Fin n) ℂ => Z.map Complex.re a b)
      {Z | (Z.map Complex.im).det ≠ 0} := fun a b => (contDiff_re_entry a b).contDiffOn
  have hY : ∀ a b, ContDiffOn ℝ ∞ (fun Z : Matrix (Fin n) (Fin n) ℂ => Z.map Complex.im a b)
      {Z | (Z.map Complex.im).det ≠ 0} := fun a b => (contDiff_im_entry a b).contDiffOn
  have hYi := contDiffOn_inv_real hY fun Z hZ => hZ
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [graphComplexStructure, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.sub_apply]
  · exact ContDiffOn.sum fun k _ => (hYi a k).mul (hX k b)
  · exact hYi a b
  · exact (hY a b).neg.sub (ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun l _ => (hX a l).mul (hYi l k)).mul (hX k b))
  · exact ContDiffOn.sum fun k _ => (hX a k).neg.mul (hYi k b)

end N20

section N21
variable {n : ℕ}

/-- The Hermitian matrix `H_P = i G_Zᵀ K Ḡ_Z` of the form `i Q(v, w̄)` in the graph frame. -/
def kernelHermitian (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • ((graphMatrix Z).transpose * K.map Complex.ofReal * (graphMatrix Z).map star)

private theorem graphMatrix_mulVec (Z : Matrix (Fin n) (Fin n) ℂ) (u : CVector n) :
    (graphMatrix Z).mulVec u = Sum.elim u (-Z.mulVec u) := by
  rw [graphMatrix, Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]

private theorem graphMatrix_map_star (Z : Matrix (Fin n) (Fin n) ℂ) :
    (graphMatrix Z).map star = graphMatrix (Z.map star) := by
  ext (i | i) j <;> simp [graphMatrix, Matrix.one_apply, apply_ite]

/-- The complexified bilinear form `x ⬝ K y` of a real matrix. -/
private def matrixForm (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    LinearMap.BilinForm ℂ (Fin n ⊕ Fin n → ℂ) :=
  Matrix.toBilin' (K.map Complex.ofReal)

private theorem matrixForm_apply (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x y : Fin n ⊕ Fin n → ℂ) :
    matrixForm K x y = dotProduct x ((K.map Complex.ofReal).mulVec y) :=
  Matrix.toBilin'_apply' _ _ _

private theorem matrixForm_isAlt (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) : (matrixForm K).IsAlt := by
  intro x
  rw [matrixForm_apply]
  have hKc : (K.map Complex.ofReal).transpose = -K.map Complex.ofReal := by
    rw [← Matrix.transpose_map, hK, Matrix.map_neg _ (fun a => Complex.ofReal_neg a)]
  have : dotProduct x ((K.map Complex.ofReal).mulVec x) =
      -dotProduct x ((K.map Complex.ofReal).mulVec x) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKc, Matrix.neg_mulVec,
      dotProduct_comm, dotProduct_neg]
  exact CharZero.eq_neg_self_iff.1 this

private theorem matrixForm_nondegenerate (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hn : K.det ≠ 0) : (matrixForm K).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 ?_
  have := Complex.ofRealHom.map_det K
  rw [show Complex.ofRealHom.mapMatrix K = K.map Complex.ofReal from rfl] at this
  rw [← this]
  simpa using hn

/-- The graph plane `im G_Z`. -/
private def graphPlane (Z : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n ⊕ Fin n → ℂ) :=
  LinearMap.range (graphMatrix Z).mulVecLin

private theorem graphPlane_finrank (Z : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (graphPlane Z) = n := by
  rw [graphPlane, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro u v huv
  have := congrArg (fun x : Fin n ⊕ Fin n → ℂ => x ∘ Sum.inl) huv
  simpa [Matrix.mulVecLin_apply, graphMatrix_mulVec] using this

/-- On the isotropic locus of a real nondegenerate alternating `K`, the conjugate graph plane is
Lagrangian. -/
private theorem graphPlane_star_lagrangian (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    IsLagrangian (matrixForm K) (graphPlane (Z.map star)) := by
  have hiso' : (graphMatrix (Z.map star)).transpose * K.map Complex.ofReal *
      graphMatrix (Z.map star) = 0 := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map star) hiso
    simp only [Matrix.map_zero _ (star_zero ℂ)] at this
    rw [← this, ← graphMatrix_map_star]
    ext i j
    simp [Matrix.mul_apply]
  refine (isotropic_half_dim _ (matrixForm_isAlt K hK) (matrixForm_nondegenerate K hn) _ ?_).1 ?_
  · rw [graphPlane_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin]
    ring
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [matrixForm_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact (frame_pairing_zero_iff _ _).2 hiso' u v

private theorem det_ne_zero_iff_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : M.det ≠ 0 ↔ ∀ v, M.mulVec v = 0 → v = 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  exact ⟨fun h v hv => by_contra fun hne => h v hne hv, fun h v hne hv => hne (h v hv)⟩

private theorem sub_star_eq (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z - Z.map star = (2 * Complex.I) • (Z.map Complex.im).map Complex.ofReal := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp; ring

/-- The pairing of `H_P` is `i Q(G_Z v, Ḡ_Z y)`. -/
private theorem kernelHermitian_pairing (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (v y : CVector n) :
    dotProduct v ((kernelHermitian K Z).mulVec y) =
      Complex.I * matrixForm K ((graphMatrix Z).mulVec v) ((graphMatrix (Z.map star)).mulVec y) := by
  rw [kernelHermitian, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, matrixForm_apply,
    graphMatrix_map_star, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v (graphMatrix Z).transpose, Matrix.vecMul_transpose]

/-- On the isotropic locus, `H_P` is Hermitian, its radical is `ker (Z - Z̄)`, and it is
nondegenerate exactly when `det Im Z ≠ 0`. -/
theorem hermitian_radical (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    (kernelHermitian K Z).IsHermitian ∧
    (∀ v : CVector n, (∀ w : CVector n, firstLinearPairing (kernelHermitian K Z) v w = 0) ↔
      (Z - Z.map star).mulVec v = 0) ∧
    ((kernelHermitian K Z).det ≠ 0 ↔ (Z.map Complex.im).det ≠ 0) := by
  have hpair := kernelHermitian_pairing K Z
  have hrad : ∀ v : CVector n, (∀ w : CVector n,
      firstLinearPairing (kernelHermitian K Z) v w = 0) ↔ (Z - Z.map star).mulVec v = 0 := by
    intro v
    have hL := graphPlane_star_lagrangian K hK hn Z hiso
    have step1 : (∀ w : CVector n, firstLinearPairing (kernelHermitian K Z) v w = 0) ↔
        ∀ y, matrixForm K ((graphMatrix Z).mulVec v) ((graphMatrix (Z.map star)).mulVec y) = 0 := by
      constructor
      · intro h y
        have := h (star y)
        rw [firstLinearPairing, star_star, hpair] at this
        exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
      · intro h w
        rw [firstLinearPairing, hpair, h, mul_zero]
    have step2 : (∀ y, matrixForm K ((graphMatrix Z).mulVec v)
        ((graphMatrix (Z.map star)).mulVec y) = 0) ↔
        (graphMatrix Z).mulVec v ∈ graphPlane (Z.map star) := by
      rw [← hL]
      constructor
      · rintro h _ ⟨y, rfl⟩
        exact h y
      · intro h y
        exact h _ ⟨y, rfl⟩
    rw [step1, step2]
    constructor
    · rintro ⟨u, hu⟩
      rw [Matrix.mulVecLin_apply, graphMatrix_mulVec, graphMatrix_mulVec, Sum.elim_eq_iff] at hu
      obtain ⟨rfl, h2⟩ := hu
      rw [Matrix.sub_mulVec, sub_eq_zero]
      exact (neg_inj.1 h2).symm
    · intro h
      refine ⟨v, ?_⟩
      rw [Matrix.sub_mulVec, sub_eq_zero] at h
      rw [Matrix.mulVecLin_apply, graphMatrix_mulVec, graphMatrix_mulVec, h]
  refine ⟨?_, hrad, ?_⟩
  · have hgb : ((graphMatrix Z).map star).conjTranspose = (graphMatrix Z).transpose := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have hKH : (K.map Complex.ofReal).conjTranspose = -K.map Complex.ofReal := by
      ext i j
      have := congrFun (congrFun hK i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp [Matrix.conjTranspose_apply, this]
    have hgT : (graphMatrix Z).transpose.conjTranspose = (graphMatrix Z).map star := by
      ext i j; simp [Matrix.conjTranspose_apply]
    unfold Matrix.IsHermitian kernelHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hgb, hKH,
      hgT, Complex.star_def, Complex.conj_I, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul,
      neg_neg, Matrix.mul_assoc]
  · rw [← Matrix.det_transpose, det_ne_zero_iff_mulVec]
    have hT : ∀ v : CVector n, (kernelHermitian K Z).transpose.mulVec v = 0 ↔
        ∀ w : CVector n, firstLinearPairing (kernelHermitian K Z) v w = 0 := by
      intro v
      constructor
      · intro h w
        rw [firstLinearPairing, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h,
          zero_dotProduct]
      · intro h
        ext j
        have := h (star (Pi.single j 1))
        rw [firstLinearPairing, star_star, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_single, mul_one] at this
        exact this
    simp only [hT, hrad]
    rw [← det_ne_zero_iff_mulVec, sub_star_eq, Matrix.det_smul]
    have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff', not_and_or, not_not]
    have := Complex.ofRealHom.map_det (Z.map Complex.im)
    rw [show Complex.ofRealHom.mapMatrix (Z.map Complex.im) =
      (Z.map Complex.im).map Complex.ofReal from rfl] at this
    rw [← this]
    simp [h2I]

end N21

section IntrinsicHermitian
variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Complex conjugation with respect to a real form. -/
def realConjugation (R : ComplexGeometry.RealForm V E) (x : E) : E :=
  R.embed (R.re x) - Complex.I • R.embed (R.im x)

/-- The form `i Q(x, ȳ)` of a bilinear form and a real form. -/
def intrinsicHermitian (R : ComplexGeometry.RealForm V E) (Q : LinearMap.BilinForm ℂ E)
    (x y : E) : ℂ := Complex.I * Q x (realConjugation R y)

/-- For a real alternating form, `i Q(x, ȳ)` is Hermitian, and on a Lagrangian `P` its radical is
`P ∩ P̄`. -/
theorem intrinsic_hermitian_radical [FiniteDimensional ℝ V] (R : ComplexGeometry.RealForm V E)
    (Q : LinearMap.BilinForm ℂ E) (ha : Q.IsAlt) (hn : Q.Nondegenerate)
    (hr : ∀ x y, Q (realConjugation R x) (realConjugation R y) = star (Q x y))
    (P : Submodule ℂ E) (hP : IsLagrangian Q P) :
    (∀ x y, intrinsicHermitian R Q x y = star (intrinsicHermitian R Q y x)) ∧
    (∀ x ∈ P, (∀ y ∈ P, intrinsicHermitian R Q x y = 0) ↔
      x ∈ ComplexGeometry.conjugate R P) := by
  have hcc : ∀ x, realConjugation R (realConjugation R x) = x := R.conjMap_conjMap
  refine ⟨fun x y => ?_, fun x _ => ?_⟩
  · unfold intrinsicHermitian
    rw [star_mul', ← hr, hcc, Complex.star_def, Complex.conj_I, ← ha.neg_eq]
    ring
  · have hmem : ∀ w, w ∈ ComplexGeometry.conjugate R P ↔ realConjugation R w ∈ P :=
      fun w => Iff.rfl
    have hlag : IsLagrangian Q (ComplexGeometry.conjugate R P) := by
      intro w
      rw [hmem, ← hP]
      have key : ∀ y, Q w (realConjugation R y) = star (Q (realConjugation R w) y) := by
        intro y
        rw [← hr, hcc]
      constructor
      · intro h y hy
        have := h (realConjugation R y) ((hmem _).2 (by rw [hcc]; exact hy))
        rwa [key, star_eq_zero] at this
      · intro h z hz
        rw [← hcc z, key, h _ ((hmem z).1 hz), star_zero]
    rw [← hlag x]
    constructor
    · intro h z hz
      have := h (realConjugation R z) ((hmem z).1 hz)
      unfold intrinsicHermitian at this
      rw [hcc] at this
      exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
    · intro h y hy
      unfold intrinsicHermitian
      rw [h _ ((hmem _).2 (by rw [hcc]; exact hy)), mul_zero]

end IntrinsicHermitian


section N22
variable {n : ℕ}

/-- The Hermitian matrix `H_L = i Π_Z B Π̄_Zᵀ` of the row plane for a form `B` on the dual. -/
def rowHermitian (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • (quotientMatrix Z * B.map Complex.ofReal * ((quotientMatrix Z).map star).transpose)

/-- The scaled musical identity `h_L(b_K v, b_K w) = k h_P(v, w)` for the dual form `-k K⁻¹`. -/
theorem musical_hermitian_scale (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.transpose = -K) (hi : K.det ≠ 0) (k : ℝ) (x y : CVector n) :
    Complex.I * dotProduct ((-K.map Complex.ofReal).mulVec x)
      (((-k • K⁻¹).map Complex.ofReal).mulVec (star ((-K.map Complex.ofReal).mulVec y))) =
      (k : ℂ) * (Complex.I * dotProduct x ((K.map Complex.ofReal).mulVec (star y))) := by
  set Kc := K.map Complex.ofReal
  have hKc : Kc.det ≠ 0 := ofReal_det_ne_zero hi
  have hinv : (K⁻¹).map Complex.ofReal = Kc⁻¹ := map_ofReal_inv hi
  have hm : (-k • K⁻¹).map Complex.ofReal = -(k : ℂ) • Kc⁻¹ := by
    rw [← hinv]
    ext i j
    simp
  have hT : Kc.transpose = -Kc := by
    rw [← Matrix.transpose_map, hK, map_ofReal_neg]
  have hs : star ((-Kc).mulVec y) = (-Kc).mulVec (star y) := by
    rw [Matrix.neg_mulVec, Matrix.neg_mulVec, star_neg, real_change_conjugation]
  have hin : ((-k • K⁻¹).map Complex.ofReal).mulVec (star ((-Kc).mulVec y)) =
      (k : ℂ) • star y := by
    rw [hs, hm, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_neg,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hKc), Matrix.neg_mulVec, Matrix.one_mulVec,
      smul_neg, neg_smul, neg_neg]
  have hout : dotProduct ((-Kc).mulVec x) (star y) = dotProduct x (Kc.mulVec (star y)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_neg,
      hT, neg_neg, dotProduct_comm]
  rw [hin, dotProduct_smul, smul_eq_mul, hout]
  ring

end N22

section N23
variable {n : ℕ}

private theorem positiveIndex_bdd (H : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {d : ℕ | ∃ P : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ P = d ∧
      ∀ v ∈ P, v ≠ 0 → 0 < (firstLinearPairing H v v).re} := by
  refine ⟨n, ?_⟩
  rintro _ ⟨P, rfl, -⟩
  exact (Submodule.finrank_le P).trans (by rw [Module.finrank_fin_fun])

private theorem le_positiveIndex (H : Matrix (Fin n) (Fin n) ℂ) (P : Submodule ℂ (Fin n → ℂ))
    (hP : ∀ v ∈ P, v ≠ 0 → 0 < (firstLinearPairing H v v).re) :
    Module.finrank ℂ P ≤ positiveIndex H :=
  le_csSup (positiveIndex_bdd H) ⟨P, rfl, hP⟩

private theorem exists_positive_subspace (H : Matrix (Fin n) (Fin n) ℂ) :
    ∃ P : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ P = positiveIndex H ∧
      ∀ v ∈ P, v ≠ 0 → 0 < (firstLinearPairing H v v).re :=
  Nat.sSup_mem (s := {d : ℕ | ∃ P : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ P = d ∧
      ∀ v ∈ P, v ≠ 0 → 0 < (firstLinearPairing H v v).re})
    ⟨0, ⊥, finrank_bot _ _, fun _ hv hne => absurd ((Submodule.mem_bot ℂ).1 hv) hne⟩
    (positiveIndex_bdd H)

private theorem firstLinearPairing_neg (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    firstLinearPairing (-H) v w = -firstLinearPairing H v w := by
  simp [firstLinearPairing, Matrix.neg_mulVec]

private theorem firstLinearPairing_add (A B : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    firstLinearPairing (A + B) v w = firstLinearPairing A v w + firstLinearPairing B v w := by
  simp [firstLinearPairing, Matrix.add_mulVec, dotProduct_add]

/-- A positive and a negative subspace meet in zero, so the two indices add up to at most `n`. -/
private theorem positiveIndex_add_le (H : Matrix (Fin n) (Fin n) ℂ) :
    positiveIndex H + positiveIndex (-H) ≤ n := by
  obtain ⟨P, hP, hPpos⟩ := exists_positive_subspace H
  obtain ⟨N, hN, hNpos⟩ := exists_positive_subspace (-H)
  have hdis : P ⊓ N = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have h1 := hPpos v (Submodule.mem_inf.1 hv).1 hne
    have h2 := hNpos v (Submodule.mem_inf.1 hv).2 hne
    rw [firstLinearPairing_neg, Complex.neg_re] at h2
    linarith
  have := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hdis, finrank_bot, add_zero] at this
  have hle := Submodule.finrank_le (P ⊔ N)
  rw [Module.finrank_fin_fun] at hle
  omega

private theorem firstLinearPairing_diagonal_re (d : Fin n → ℝ) (v : Fin n → ℂ) :
    (firstLinearPairing (Matrix.diagonal fun j => (d j : ℂ)) v v).re = ∑ j, d j * ‖v j‖ ^ 2 := by
  simp only [firstLinearPairing, Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The vectors supported on the indices where `p` holds. -/
private def supported (p : Fin n → Prop) [DecidablePred p] : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (LinearMap.funLeft ℂ ℂ (Subtype.val : {j // ¬ p j} → Fin n))

private theorem mem_supported (p : Fin n → Prop) [DecidablePred p] (v : Fin n → ℂ) :
    v ∈ supported p ↔ ∀ j, ¬ p j → v j = 0 := by
  simp only [supported, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply,
    Pi.zero_apply, Subtype.forall]

private theorem finrank_supported (p : Fin n → Prop) [DecidablePred p] :
    Module.finrank ℂ (supported p) = Fintype.card {j // p j} := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {j // ¬ p j} → Fin n))
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _
    Subtype.val_injective), finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fin_fun, Fintype.card_subtype_compl, Fintype.card_fin] at h
  have hle : Fintype.card {j // p j} ≤ n := by
    simpa using Fintype.card_subtype_le p
  rw [supported]
  omega

/-- The positive index of a diagonal matrix of signs is the number of entries `1`. -/
private theorem positiveIndex_diagonal (d : Fin n → ℝ) (hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0) :
    positiveIndex (Matrix.diagonal fun j => (d j : ℂ)) = Fintype.card {j // d j = 1} := by
  classical
  refine IsGreatest.csSup_eq ⟨⟨supported (fun j => d j = 1), finrank_supported _, ?_⟩, ?_⟩
  · intro v hv hne
    rw [firstLinearPairing_diagonal_re]
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hk1 : d k = 1 := by
      by_contra h
      exact hk ((mem_supported _ v).1 hv k h)
    have : ∀ j, d j * ‖v j‖ ^ 2 = ‖v j‖ ^ 2 := by
      intro j
      by_cases hj : d j = 1
      · rw [hj, one_mul]
      · rw [(mem_supported _ v).1 hv j hj, norm_zero]; ring
    simp only [this]
    exact lt_of_lt_of_le (by positivity : 0 < ‖v k‖ ^ 2)
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ k))
  · rintro _ ⟨P, rfl, hP⟩
    have hdis : P ⊓ supported (fun j => d j ≠ 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      have h1 := hP v (Submodule.mem_inf.1 hv).1 hne
      rw [firstLinearPairing_diagonal_re] at h1
      have : ∀ j, d j * ‖v j‖ ^ 2 ≤ 0 := by
        intro j
        rcases hd j with h | h | h
        · rw [(mem_supported _ v).1 (Submodule.mem_inf.1 hv).2 j (by simp [h]), norm_zero]
          simp
        · rw [h]; nlinarith [norm_nonneg (v j)]
        · rw [h, zero_mul]
      linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => this j]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (supported fun j => d j ≠ 1)
    rw [hdis, finrank_bot, add_zero, finrank_supported] at h1
    have hle := Submodule.finrank_le (P ⊔ supported fun j => d j ≠ 1)
    rw [Module.finrank_fin_fun] at hle
    have hc := Fintype.card_subtype_compl (fun j => d j = 1)
    simp only [Fintype.card_fin] at hc
    have hc' : Fintype.card {j // d j ≠ 1} = Fintype.card {j // ¬ d j = 1} := rfl
    have hle2 : Fintype.card {j // d j = 1} ≤ n :=
      (Fintype.card_subtype_le (fun j => d j = 1)).trans (by simp)
    omega

private theorem inertia_diagonal (d : Fin n → ℝ) (hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0) :
    inertia (Matrix.diagonal fun j => (d j : ℂ)) =
      (Fintype.card {j // d j = 1}, Fintype.card {j // d j = -1}) := by
  have hneg : -(Matrix.diagonal fun j => (d j : ℂ)) = Matrix.diagonal fun j => ((-d j : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  unfold inertia negativeIndex
  rw [positiveIndex_diagonal d hd, hneg, positiveIndex_diagonal (fun j => -d j)
    (fun j => by rcases hd j with h | h | h <;> simp [h])]
  congr 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by constructor <;> intro h <;> linarith)

/-- The linear automorphism of `ℂⁿ` given by an invertible complex matrix. -/
private def matrixEquiv (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective A.toLin'
    ⟨Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA)),
      Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA))⟩

private theorem firstLinearPairing_congr (H A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    firstLinearPairing (A.transpose * H * A.map star) v v =
      firstLinearPairing H (A.mulVec v) (A.mulVec v) := by
  unfold firstLinearPairing
  rw [mulVec_triple, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  congr 2
  rw [← star_mulVec_star, star_star]

private theorem inertia_congr (H A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    inertia (A.transpose * H * A.map star) = inertia H := by
  have hpos : ∀ H' : Matrix (Fin n) (Fin n) ℂ,
      positiveIndex (A.transpose * H' * A.map star) = positiveIndex H' := fun H' =>
    positiveIndex_congr (matrixEquiv A hA) fun v => firstLinearPairing_congr H' A v
  unfold inertia negativeIndex
  rw [hpos, ← hpos (-H), Matrix.mul_neg, Matrix.neg_mul]

/-- Sylvester: a Hermitian matrix is congruent, `Aᵀ H Ā`, to a diagonal matrix of signs, whose
numbers of `+1` and `-1` are its inertia. -/
theorem hermitian_inertia (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.det ≠ 0 ∧
      ∃ d : Fin n → ℝ, (∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0) ∧
      A.transpose*H*(A.map star) = Matrix.diagonal (fun j => (d j : ℂ)) ∧
      inertia H = (Fintype.card {j // d j = 1}, Fintype.card {j // d j = -1}) := by
  set U : Matrix (Fin n) (Fin n) ℂ := ↑hH.eigenvectorUnitary
  set lam := hH.eigenvalues
  have hD : U.conjTranspose * H * U = Matrix.diagonal fun j => (lam j : ℂ) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simp only [Matrix.star_eq_conjTranspose] at this
    exact this
  let sc : Fin n → ℝ := fun j => if lam j = 0 then 1 else (Real.sqrt |lam j|)⁻¹
  let d : Fin n → ℝ := fun j => if 0 < lam j then 1 else if lam j < 0 then -1 else 0
  have hsc : ∀ j, 0 < sc j := by
    intro j
    simp only [sc]
    split_ifs with h
    · exact one_pos
    · exact inv_pos.2 (Real.sqrt_pos.2 (abs_pos.2 h))
  have hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0 := by
    intro j; simp only [d]; split_ifs <;> simp
  have hscd : ∀ j, sc j * lam j * sc j = d j := by
    intro j
    simp only [sc, d]
    rcases lt_trichotomy (lam j) 0 with h | h | h
    · rw [if_neg h.ne, if_neg (not_lt.2 h.le), if_pos h, abs_of_neg h]
      have h1 : Real.sqrt (-lam j) ^ 2 = -lam j := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt (-lam j) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      field_simp
      nlinarith
    · simp [h]
    · rw [if_neg h.ne', if_pos h, abs_of_pos h]
      have h1 : Real.sqrt (lam j) ^ 2 = lam j := Real.sq_sqrt h.le
      have h2 : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      field_simp
      nlinarith
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => (sc j : ℂ)
  let A : Matrix (Fin n) (Fin n) ℂ := U.map star * S
  have hAT : A.transpose = S * U.conjTranspose := by
    simp only [A, S, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rfl
  have hAs : A.map star = U * S := by
    ext i j
    simp [A, S, Matrix.mul_apply, Matrix.diagonal_apply]
  have hkey : A.transpose * H * A.map star = Matrix.diagonal fun j => (d j : ℂ) := by
    rw [hAT, hAs]
    calc S * U.conjTranspose * H * (U * S) = S * (U.conjTranspose * H * U) * S := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun j => (d j : ℂ) := by
          rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1
          ext j
          rw [← hscd j]
          push_cast
          ring
  have hUdet : U.det ≠ 0 := by
    have hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary.2
    have := Matrix.det_of_mem_unitary hu
    intro h0
    rw [h0] at this
    simpa using Unitary.star_mul_self_of_mem this
  have hAdet : A.det ≠ 0 := by
    simp only [A, S, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (hsc j).ne')
    have := (starRingEnd ℂ).map_det U
    rw [show (starRingEnd ℂ).mapMatrix U = U.map star from rfl] at this
    rw [← this]
    simpa using hUdet
  refine ⟨A, hAdet, d, hd, hkey, ?_⟩
  rw [← inertia_congr H A hAdet, hkey, inertia_diagonal d hd]

/-- Inertia is invariant under congruence `H ↦ Aᵀ H Ā` by an invertible `A`. -/
theorem inertia_congruence (H A : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (hA : A.det ≠ 0) :
    inertia (A.transpose*H*(A.map star)) = inertia H :=
  inertia_congr H A hA

/-- Positive real scaling preserves inertia. -/
private theorem inertia_pos_smul (H' : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 < c) :
    inertia ((c : ℂ) • H') = inertia H' := by
  set A : Matrix (Fin n) (Fin n) ℂ := (Real.sqrt c : ℂ) • 1
  have hA : A.det ≠ 0 := by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hc).ne')
  have hAt : A.transpose * H' * A.map star = (c : ℂ) • H' := by
    have hs : A.map star = A := by
      ext i j
      by_cases h : i = j <;> simp [A, h]
    rw [hs]
    simp only [A, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  rw [← hAt, inertia_congr H' A hA]

/-- Positive scaling preserves inertia and negative scaling exchanges its entries. -/
theorem inertia_scaling (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (k : ℝ) :
    (0 < k → inertia ((k : ℂ) • H) = inertia H) ∧
    (k < 0 → inertia ((k : ℂ) • H) = (inertia H).swap) := by
  have hpos := inertia_pos_smul (n := n)
  refine ⟨hpos H k, fun hk => ?_⟩
  have : (k : ℂ) • H = ((-k : ℝ) : ℂ) • -H := by
    rw [smul_neg, ← neg_smul]; push_cast; ring_nf
  rw [this, hpos (-H) (-k) (by linarith)]
  unfold inertia negativeIndex
  rw [neg_neg]
  rfl

private theorem norm_firstLinearPairing_le (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖firstLinearPairing M v v‖ ≤ (∑ i, ∑ j, ‖M i j‖) * ∑ k, ‖v k‖ ^ 2 := by
  set N := ∑ k, ‖v k‖ ^ 2
  have hN : ∀ i, ‖v i‖ ^ 2 ≤ N := fun i =>
    Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  unfold firstLinearPairing
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
  have h1 := hN i
  have h2 := hN j
  have : ‖v i‖ * ‖v j‖ ≤ N := by nlinarith [norm_nonneg (v i), norm_nonneg (v j)]
  nlinarith [norm_nonneg (M i j), norm_nonneg (v i), norm_nonneg (v j)]

/-- A matrix close to a diagonal matrix with entries `1` on the support of `p` is positive on the
vectors supported there. -/
private theorem positive_of_close (D : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n → Prop) [DecidablePred p] (hD : ∀ j, p j → D j = 1)
    (hM : ∑ i, ∑ j, ‖(M - Matrix.diagonal fun j => (D j : ℂ)) i j‖ < 1) :
    ∀ v ∈ supported p, v ≠ 0 → 0 < (firstLinearPairing M v v).re := by
  intro v hv hne
  have hsplit : M = Matrix.diagonal (fun j => (D j : ℂ)) +
      (M - Matrix.diagonal fun j => (D j : ℂ)) := by abel
  rw [hsplit, firstLinearPairing_add, Complex.add_re, firstLinearPairing_diagonal_re]
  have hdiag : ∑ j, D j * ‖v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j
    · rw [hD j hj, one_mul]
    · rw [(mem_supported p v).1 hv j hj, norm_zero]; ring
  rw [hdiag]
  have hNpos : 0 < ∑ j, ‖v j‖ ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ k))
  have hb := norm_firstLinearPairing_le (M - Matrix.diagonal fun j => (D j : ℂ)) v
  have hre := Complex.abs_re_le_norm (firstLinearPairing (M - Matrix.diagonal fun j => (D j : ℂ)) v v)
  have := abs_le.1 (hre.trans hb)
  nlinarith

/-- The inertia of a continuous family of nondegenerate Hermitian matrices is locally constant. -/
theorem inertia_locally_constant {S : Type s} [TopologicalSpace S]
    (H : S → Matrix (Fin n) (Fin n) ℂ) (hc : Continuous H)
    (hh : ∀ s, (H s).IsHermitian) (hn : ∀ s, (H s).det ≠ 0) :
    IsLocallyConstant (fun s => inertia (H s)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s₀
  obtain ⟨A, hA, d, hd, hAd, -⟩ := hermitian_inertia (H s₀) (hh s₀)
  have hd0 : ∀ j, d j = 1 ∨ d j = -1 := by
    have hdet : (Matrix.diagonal fun j => (d j : ℂ)).det ≠ 0 := by
      rw [← hAd, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      refine mul_ne_zero (mul_ne_zero hA (hn s₀)) ?_
      have := (starRingEnd ℂ).map_det A
      rw [show (starRingEnd ℂ).mapMatrix A = A.map star from rfl] at this
      rw [← this]
      simpa using hA
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hdet
    intro j
    rcases hd j with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by simp [h]) (hdet j (Finset.mem_univ j))
  set G : S → Matrix (Fin n) (Fin n) ℂ := fun s => A.transpose * H s * A.map star
  have hG : Continuous G := (continuous_const.matrix_mul hc).matrix_mul continuous_const
  have hev : ∀ᶠ s in 𝓝 s₀,
      ∑ i, ∑ j, ‖(G s - Matrix.diagonal fun j => (d j : ℂ)) i j‖ < 1 := by
    have hcont : Continuous fun s =>
        ∑ i, ∑ j, ‖(G s - Matrix.diagonal fun j => (d j : ℂ)) i j‖ := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((hG.matrix_elem i j).sub continuous_const).norm
    have hG0 : G s₀ = Matrix.diagonal fun j => (d j : ℂ) := hAd
    have h0 : (∑ i, ∑ j, ‖(G s₀ - Matrix.diagonal fun j => (d j : ℂ)) i j‖) = 0 := by
      simp [hG0]
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simp only [h0]; norm_num))
  filter_upwards [hev] with s hs
  show inertia (H s) = inertia (H s₀)
  rw [← inertia_congr (H s) A hA, ← inertia_congr (H s₀) A hA, hAd, inertia_diagonal d hd]
  change inertia (G s) = _
  have hp := le_positiveIndex (G s) _ (positive_of_close d (G s) (fun j => d j = 1)
    (fun j h => h) hs)
  have hq := le_positiveIndex (-G s) _ (positive_of_close (fun j => -d j) (-G s)
    (fun j => d j = -1) (fun j h => by simp [h]) (by
      have : -G s - (Matrix.diagonal fun j => ((-d j : ℝ) : ℂ)) =
          -(G s - Matrix.diagonal fun j => (d j : ℂ)) := by
        ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp; ring
      rw [this]
      simp only [Matrix.neg_apply, norm_neg]
      exact hs))
  rw [finrank_supported] at hp hq
  have hsum := positiveIndex_add_le (G s)
  have hcard : Fintype.card {j // d j = 1} + Fintype.card {j // d j = -1} = n := by
    have hc := Fintype.card_subtype_compl (fun j => d j = 1)
    have heq : Fintype.card {j // ¬ d j = 1} = Fintype.card {j // d j = -1} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
        rcases hd0 j with h | h <;> norm_num [h])
    have hle : Fintype.card {j // d j = 1} ≤ n :=
      (Fintype.card_subtype_le (fun j => d j = 1)).trans (by simp)
    simp only [Fintype.card_fin] at hc
    omega
  unfold inertia negativeIndex
  ext <;> simp only <;> omega

/-- On a connected base, a continuous family of nondegenerate Hermitian matrices has constant
inertia. -/
theorem inertia_connected {S : Type s} [TopologicalSpace S] [PreconnectedSpace S]
    (H : S → Matrix (Fin n) (Fin n) ℂ) (hc : Continuous H)
    (hh : ∀ s, (H s).IsHermitian) (hn : ∀ s, (H s).det ≠ 0) (x y : S) :
    inertia (H x) = inertia (H y) :=
  (inertia_locally_constant H hc hh hn).apply_eq_of_preconnectedSpace x y

end N23

section N24

/-- The positive index of a real symmetric matrix: the largest dimension of a subspace on which
its quadratic form is positive definite. -/
def realPositiveIndex {I : Type u} [Fintype I] [DecidableEq I] (G : Matrix I I ℝ) : ℕ :=
  sSup {d : ℕ | ∃ P : Submodule ℝ (I → ℝ), Module.finrank ℝ P = d ∧
    ∀ v ∈ P, v ≠ 0 → 0 < dotProduct v (G.mulVec v)}

/-- The real inertia: positive index, then the positive index of the negative. -/
def realInertia {I : Type u} [Fintype I] [DecidableEq I] (G : Matrix I I ℝ) : ℕ × ℕ :=
  (realPositiveIndex G, realPositiveIndex (-G))

private theorem ofReal_dotProduct {I : Type*} [Fintype I] (x y : I → ℝ) (M : Matrix I I ℝ) :
    dotProduct (fun j => (x j : ℂ)) ((M.map Complex.ofReal).mulVec fun j => (y j : ℂ)) =
      ((dotProduct x (M.mulVec y) : ℝ) : ℂ) := by
  simp [dotProduct, Matrix.mulVec]

private theorem map_ofReal_mul' {I : Type*} [Fintype I] (A B : Matrix I I ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- A vector of the kernel plane is the column frame applied to its `U` part. -/
private theorem kernel_eq_graphMatrix {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (p : Fin n ⊕ Fin n → ℂ)
    (hp : (quotientMatrix Z).mulVec p = 0) :
    p = (graphMatrix Z).mulVec (fun i => p (Sum.inl i)) := by
  rw [graphMatrix_mulVec]
  have h2 : (fun i => p (Sum.inr i)) = -Z.mulVec (fun i => p (Sum.inl i)) := by
    have := hp
    rw [← Sum.elim_comp_inl_inr p, quotientMatrix_mulVec_elim] at this
    exact eq_neg_of_add_eq_zero_right this
  ext (i | i)
  · rfl
  · exact congrFun h2 i

private theorem graphMatrix_star_mulVec {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (u : CVector n) :
    (graphMatrix (Z.map star)).mulVec (star u) = star ((graphMatrix Z).mulVec u) := by
  rw [graphMatrix_mulVec, graphMatrix_mulVec, ← star_mulVec_star, star_star]
  ext (i | i) <;> simp

/-- On the isotropic locus the graph complex structure preserves the form: `Jᵀ K J = K`. -/
private theorem graph_symplectic {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    (graphComplexStructure Z).transpose * K * graphComplexStructure Z = K := by
  set J := graphComplexStructure Z
  set Jc := J.map Complex.ofReal
  set Kc := K.map Complex.ofReal
  have he := (graphComplexStructure_eigen Z hZ).1
  have hP : ∀ p, (quotientMatrix Z).mulVec p = 0 → Jc.mulVec p = -Complex.I • p :=
    fun p hp => (he p).2 hp
  have hQ : ∀ q, (quotientMatrix Z).mulVec (star q) = 0 → Jc.mulVec q = Complex.I • q := by
    intro q hq
    have h1 := (he (star q)).2 hq
    rw [mulVec_star_ofReal] at h1
    have := congrArg star h1
    rw [star_star, star_smul, star_star] at this
    rw [this]
    simp
  have hframe := kernel_eq_graphMatrix Z
  have hisoP : ∀ p p', (quotientMatrix Z).mulVec p = 0 → (quotientMatrix Z).mulVec p' = 0 →
      dotProduct p (Kc.mulVec p') = 0 := by
    intro p p' hp hp'
    rw [hframe p hp, hframe p' hp']
    exact (frame_pairing_zero_iff _ _).2 hiso _ _
  have hisoQ : ∀ q q', (quotientMatrix Z).mulVec (star q) = 0 →
      (quotientMatrix Z).mulVec (star q') = 0 → dotProduct q (Kc.mulVec q') = 0 := by
    intro q q' hq hq'
    have h1 := hisoP _ _ hq hq'
    have h2 : star (dotProduct (star q) (Kc.mulVec (star q'))) = dotProduct q (Kc.mulVec q') := by
      simp [dotProduct, Matrix.mulVec, Kc, star_sum, mul_comm]
    rw [← h2, h1, star_zero]
  have hB : ∀ x y : Fin n ⊕ Fin n → ℂ,
      dotProduct x (((J.transpose * K * J - K).map Complex.ofReal).mulVec y) =
        dotProduct (Jc.mulVec x) (Kc.mulVec (Jc.mulVec y)) - dotProduct x (Kc.mulVec y) := by
    intro x y
    rw [Matrix.map_sub _ (fun a b => Complex.ofReal_sub a b), map_ofReal_mul', map_ofReal_mul',
      Matrix.transpose_map, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Jc.transpose, Matrix.vecMul_transpose]
  have hzero : ∀ x y : Fin n ⊕ Fin n → ℂ,
      dotProduct x (((J.transpose * K * J - K).map Complex.ofReal).mulVec y) = 0 := by
    intro x y
    obtain ⟨p, q, rfl, hp, hq⟩ := decompose_kernel_conj Z hZ x
    obtain ⟨p', q', rfl, hp', hq'⟩ := decompose_kernel_conj Z hZ y
    rw [hB]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hP p hp, hP p' hp', hQ q hq,
      hQ q' hq', Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hisoP p p' hp hp', hisoQ q q' hq hq']
    linear_combination (-(dotProduct q (Kc.mulVec p')) - dotProduct p (Kc.mulVec q')) *
      Complex.I_mul_I
  have hM : (J.transpose * K * J - K).map Complex.ofReal = 0 := by
    ext i j
    have := hzero (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mulVec_single_one, dotProduct_single] using this
  have h0 : J.transpose * K * J - K = 0 := by
    ext i j
    have := congrFun (congrFun hM i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
    exact_mod_cast this
  exact sub_eq_zero.1 h0

/-- The dimensions of subspaces of a real vector space on which a function is positive. -/
private def realDims {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ) : Set ℕ :=
  {d | ∃ P : Submodule ℝ V, Module.finrank ℝ P = d ∧ ∀ v ∈ P, v ≠ 0 → 0 < f v}

private theorem realDims_congr {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (T : V ≃ₗ[ℝ] V') (f : V → ℝ) (f' : V' → ℝ) (h : ∀ v, f v = f' (T v)) :
    realDims f = realDims f' := by
  ext d
  constructor
  · rintro ⟨P, hd, hpos⟩
    refine ⟨P.map T.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hne
    rw [LinearEquiv.coe_coe, ← h]
    exact hpos v hv fun hz => hne (by simp [hz])
  · rintro ⟨P, hd, hpos⟩
    refine ⟨P.map T.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hd], ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hne
    rw [LinearEquiv.coe_coe, h, LinearEquiv.apply_symm_apply]
    exact hpos v hv fun hz => hne (by simp [hz])

private theorem realDims_scale {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ) {c : ℝ}
    (hc : 0 < c) : realDims (fun v => c * f v) = realDims f := by
  ext d
  simp only [realDims, Set.mem_ofPred_eq]
  refine exists_congr fun P => and_congr_right fun _ => forall₂_congr fun v _ => ?_
  exact imp_congr_right fun _ => ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩

/-- The real index of `Re(vᵀ D v̄)` on `ℂⁿ` for a diagonal matrix of signs is twice the number of
entries `1`. -/
private theorem realDims_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0) :
    sSup (realDims fun u : Fin n → ℂ =>
      (firstLinearPairing (Matrix.diagonal fun j => (d j : ℂ)) u u).re) =
      2 * Fintype.card {j // d j = 1} := by
  classical
  refine IsGreatest.csSup_eq ⟨⟨(supported fun j => d j = 1).restrictScalars ℝ, ?_, ?_⟩, ?_⟩
  · exact (finrank_real_of_complex (supported fun j => d j = 1)).trans
      (by rw [finrank_supported])
  · intro v hv hne
    beta_reduce
    rw [firstLinearPairing_diagonal_re]
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hk1 : d k = 1 := by
      by_contra h
      exact hk ((mem_supported _ v).1 hv k h)
    have : ∀ j, d j * ‖v j‖ ^ 2 = ‖v j‖ ^ 2 := by
      intro j
      by_cases hj : d j = 1
      · rw [hj, one_mul]
      · rw [(mem_supported _ v).1 hv j hj, norm_zero]; ring
    simp only [this]
    exact lt_of_lt_of_le (by positivity : 0 < ‖v k‖ ^ 2)
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ k))
  · rintro _ ⟨P, rfl, hP⟩
    have hdis : P ⊓ (supported fun j => d j ≠ 1).restrictScalars ℝ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hne
      have h1 := hP v (Submodule.mem_inf.1 hv).1 hne
      beta_reduce at h1
      rw [firstLinearPairing_diagonal_re] at h1
      have h2 : v ∈ supported fun j => d j ≠ 1 := (Submodule.mem_inf.1 hv).2
      have : ∀ j, d j * ‖v j‖ ^ 2 ≤ 0 := by
        intro j
        rcases hd j with h | h | h
        · rw [(mem_supported _ v).1 h2 j (by simp [h]), norm_zero]
          simp
        · rw [h]; nlinarith [norm_nonneg (v j)]
        · rw [h, zero_mul]
      linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => this j]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P
      ((supported fun j => d j ≠ 1).restrictScalars ℝ)
    rw [hdis, finrank_bot, add_zero] at h1
    have h3 : Module.finrank ℝ ((supported fun j => d j ≠ 1).restrictScalars ℝ) =
        2 * Fintype.card {j // d j ≠ 1} :=
      (finrank_real_of_complex (supported fun j => d j ≠ 1)).trans (by rw [finrank_supported])
    have hle := Submodule.finrank_le (P ⊔ (supported fun j => d j ≠ 1).restrictScalars ℝ)
    rw [finrank_real_of_complex, Module.finrank_fin_fun] at hle
    have hc := Fintype.card_subtype_compl (fun j => d j = 1)
    simp only [Fintype.card_fin] at hc
    have hc' : Fintype.card {j // d j ≠ 1} = Fintype.card {j // ¬ d j = 1} := rfl
    have hle2 : Fintype.card {j // d j = 1} ≤ n :=
      (Fintype.card_subtype_le (fun j => d j = 1)).trans (by simp)
    omega

/-- The real index of `Re(vᵀ H v̄)` on `ℂⁿ` is twice the positive index of a Hermitian `H`. -/
private theorem realDims_hermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    sSup (realDims fun u : Fin n → ℂ => (firstLinearPairing H u u).re) = 2 * positiveIndex H := by
  obtain ⟨A, hA, d, hd, hAd, hin⟩ := hermitian_inertia H hH
  have hpos : positiveIndex H = Fintype.card {j // d j = 1} := congrArg Prod.fst hin
  rw [hpos, ← realDims_diagonal d hd, ← hAd]
  congr 1
  refine (realDims_congr ((matrixEquiv A hA).restrictScalars ℝ) _ _ fun v => ?_).symm
  rw [firstLinearPairing_congr]
  rfl


private theorem real_mulVec_dotProduct {I : Type*} [Fintype I] (J : Matrix I I ℝ) (x u : I → ℝ) :
    dotProduct (J.mulVec x) u = dotProduct x (J.transpose.mulVec u) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- On the isotropic locus, `JᵀK = -KJ`. -/
private theorem graph_transpose_form {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    (graphComplexStructure Z).transpose * K = -(K * graphComplexStructure Z) := by
  set J := graphComplexStructure Z
  have hJJ : J * J = -1 := graphComplexStructure_square Z hZ
  have hs := graph_symplectic K Z hZ hiso
  calc J.transpose * K = J.transpose * K * (J * -J) := by
        rw [Matrix.mul_neg, hJJ, neg_neg, Matrix.mul_one]
    _ = (J.transpose * K * J) * -J := by simp only [Matrix.mul_assoc]
    _ = -(K * J) := by rw [hs, Matrix.mul_neg]

private theorem graph_metric_pairing_aux {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hKn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0)
    (x y : Fin n ⊕ Fin n → ℝ) :
    let J := graphComplexStructure Z
    let xc : Fin n ⊕ Fin n → ℂ := fun j => x j
    let yc : Fin n ⊕ Fin n → ℂ := fun j => y j
    let jx : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec x j
    let jy : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec y j
    Complex.I * dotProduct (xc + Complex.I • jx)
      ((K.map Complex.ofReal).mulVec (star (yc + Complex.I • jy))) =
      2*((dotProduct x ((K*J).mulVec y) : ℝ) : ℂ) + 2*Complex.I*((dotProduct x (K.mulVec y) : ℝ) : ℂ) := by
  intro J xc yc jx jy
  have hT : J.transpose * K = -(K * J) := graph_transpose_form K Z hZ hiso
  have hs : J.transpose * K * J = K := graph_symplectic K Z hZ hiso
  have hstar : star (yc + Complex.I • jy) = yc - Complex.I • jy := by
    ext j
    simp [yc, jy, sub_eq_add_neg]
  have e1 : dotProduct xc ((K.map Complex.ofReal).mulVec yc) =
      ((dotProduct x (K.mulVec y) : ℝ) : ℂ) := ofReal_dotProduct x y K
  have e2 : dotProduct xc ((K.map Complex.ofReal).mulVec jy) =
      ((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ) := by
    rw [show jy = fun j => ((J.mulVec y) j : ℂ) from rfl, ofReal_dotProduct, Matrix.mulVec_mulVec]
  have e3 : dotProduct jx ((K.map Complex.ofReal).mulVec yc) =
      -((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ) := by
    rw [show jx = fun j => ((J.mulVec x) j : ℂ) from rfl, ofReal_dotProduct, real_mulVec_dotProduct,
      Matrix.mulVec_mulVec, hT, Matrix.neg_mulVec, dotProduct_neg, Complex.ofReal_neg]
  have e4 : dotProduct jx ((K.map Complex.ofReal).mulVec jy) =
      ((dotProduct x (K.mulVec y) : ℝ) : ℂ) := by
    rw [show jx = fun j => ((J.mulVec x) j : ℂ) from rfl,
      show jy = fun j => ((J.mulVec y) j : ℂ) from rfl, ofReal_dotProduct, real_mulVec_dotProduct,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs]
  rw [hstar, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, add_dotProduct, add_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, e1, e2, e3, e4]
  simp only [smul_eq_mul]
  linear_combination (-Complex.I * ((dotProduct x (K.mulVec y) : ℝ) : ℂ) -
    2 * ((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ)) * Complex.I_mul_I

/-- On the isotropic real-transverse locus, `J` preserves `K`, `g = K J` is symmetric and
nondegenerate, and its real signature is twice the inertia of `H_P`. -/
theorem graph_metric {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hKn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    let J := graphComplexStructure Z
    J.transpose*K*J = K ∧ (K*J).transpose = K*J ∧ (K*J).det ≠ 0 ∧
      realInertia (K*J) = (2*(inertia (kernelHermitian K Z)).1, 2*(inertia (kernelHermitian K Z)).2) := by
  intro J
  have hJJ : J * J = -1 := graphComplexStructure_square Z hZ
  have hT : J.transpose * K = -(K * J) := graph_transpose_form K Z hZ hiso
  have hJdet : J.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_neg, Matrix.det_one] at this
    simp at this
  refine ⟨graph_symplectic K Z hZ hiso, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hK, Matrix.mul_neg, hT, neg_neg]
  · rw [Matrix.det_mul]
    exact mul_ne_zero hKn hJdet
  · set H := kernelHermitian K Z
    have hH : H.IsHermitian := (hermitian_radical K hK hKn Z hiso).1
    -- the real isomorphism `x ↦ (x + iJx)|_U` onto `ℂⁿ`
    let φl : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
      { toFun := fun x i => (x (Sum.inl i) : ℂ) + Complex.I * ((J.mulVec x) (Sum.inl i) : ℂ)
        map_add' := fun x y => by
          ext i; simp only [Pi.add_apply, Matrix.mulVec_add, Complex.ofReal_add]; ring
        map_smul' := fun c x => by
          ext i
          simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul, Complex.ofReal_mul,
            RingHom.id_apply, Complex.real_smul]
          ring }
    have hv : ∀ x : Fin n ⊕ Fin n → ℝ,
        (graphMatrix Z).mulVec (φl x) = (fun j => (x j : ℂ)) + Complex.I • fun j => (J.mulVec x j : ℂ) := by
      intro x
      set v : Fin n ⊕ Fin n → ℂ := (fun j => (x j : ℂ)) + Complex.I • fun j => (J.mulVec x j : ℂ)
      have hJv : (J.map Complex.ofReal).mulVec v = -Complex.I • v := by
        have h1 : (J.map Complex.ofReal).mulVec (fun j => (x j : ℂ)) =
            fun j => (J.mulVec x j : ℂ) := by
          ext j; simp [Matrix.mulVec, dotProduct]
        have h2 : (J.map Complex.ofReal).mulVec (fun j => (J.mulVec x j : ℂ)) =
            -fun j => (x j : ℂ) := by
          ext j
          have := congrFun (congrArg (fun M => M.mulVec x) hJJ) j
          simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
            at this
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.neg_apply] at this ⊢
          rw [← Complex.ofReal_neg, ← this]
          push_cast
          rfl
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2]
        ext j
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, smul_neg]
        linear_combination (J.mulVec x j : ℂ) * Complex.I_mul_I
      have hq := ((graphComplexStructure_eigen Z hZ).1 v).1 hJv
      rw [kernel_eq_graphMatrix Z v hq]
      rfl
    have hpair : ∀ x : Fin n ⊕ Fin n → ℝ,
        (firstLinearPairing H (φl x) (φl x)).re = 2 * dotProduct x ((K * J).mulVec x) := by
      intro x
      have hp := graph_metric_pairing_aux K hK hKn Z hZ hiso x x
      simp only at hp
      rw [firstLinearPairing, kernelHermitian_pairing, graphMatrix_star_mulVec, hv, matrixForm_apply,
        hp]
      simp
      rfl
    have hinj : Function.Injective φl := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h0 := hv x
      rw [hx, Matrix.mulVec_zero] at h0
      ext j
      have := congrArg (fun f => (f j).re) h0
      simpa using this.symm
    have hdim : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = Module.finrank ℝ (Fin n → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        finrank_real_of_complex, Module.finrank_fin_fun]
      ring
    let φ : (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℂ) :=
      LinearEquiv.ofBijective φl
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
    have hidx : ∀ (H' : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        H'.IsHermitian → (∀ x, (firstLinearPairing H' (φl x) (φl x)).re =
          2 * dotProduct x (G.mulVec x)) → realPositiveIndex G = 2 * positiveIndex H' := by
      intro H' G hH' hG
      rw [← realDims_hermitian H' hH', realPositiveIndex,
        show {d : ℕ | ∃ P : Submodule ℝ (Fin n ⊕ Fin n → ℝ), Module.finrank ℝ P = d ∧
          ∀ v ∈ P, v ≠ 0 → 0 < dotProduct v (G.mulVec v)} =
          realDims (fun x => dotProduct x (G.mulVec x)) from rfl,
        ← realDims_scale _ (two_pos : (0 : ℝ) < 2)]
      congr 1
      exact realDims_congr φ _ _ fun x => (hG x).symm
    refine Prod.ext (hidx H (K * J) hH hpair) (hidx (-H) (-(K * J)) hH.neg fun x => ?_)
    rw [firstLinearPairing_neg, Complex.neg_re, hpair, Matrix.neg_mulVec, dotProduct_neg]
    ring

/-- The pairing identity `h(x + iJx, y + iJy) = 2 g(x, y) + 2i Q(x, y)` with `g(x, y) = Q(x, Jy)`. -/
theorem graph_metric_pairing {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hKn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0)
    (x y : Fin n ⊕ Fin n → ℝ) :
    let J := graphComplexStructure Z
    let xc : Fin n ⊕ Fin n → ℂ := fun j => x j
    let yc : Fin n ⊕ Fin n → ℂ := fun j => y j
    let jx : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec x j
    let jy : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec y j
    Complex.I * dotProduct (xc + Complex.I • jx)
      ((K.map Complex.ofReal).mulVec (star (yc + Complex.I • jy))) =
      2*((dotProduct x ((K*J).mulVec y) : ℝ) : ℂ) + 2*Complex.I*((dotProduct x (K.mulVec y) : ℝ) : ℂ) :=
  graph_metric_pairing_aux K hK hKn Z hZ hiso x y

end N24

section N25
variable {n : ℕ}

private theorem splitForm_map (C : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks 0 C (-C.transpose) 0).map Complex.ofReal =
      Matrix.fromBlocks 0 (C.map Complex.ofReal) (-(C.map Complex.ofReal).transpose) 0 := by
  rw [Matrix.fromBlocks_map, Matrix.map_zero _ Complex.ofReal_zero, map_ofReal_neg,
    Matrix.transpose_map]

private theorem splitForm_inv (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0) :
    (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹ =
      Matrix.fromBlocks 0 (-C⁻¹.transpose) C⁻¹ 0 := by
  have hu : IsUnit C.det := isUnit_iff_ne_zero.2 hc
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp [Matrix.mul_nonsing_inv _ hu, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hu]

/-- The complexified dual form `-k K⁻¹` of a split form. -/
private theorem splitDual_map (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0) (k : ℝ) :
    ((-k • (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹).map Complex.ofReal) =
      Matrix.fromBlocks 0 ((k : ℂ) • (C.map Complex.ofReal)⁻¹.transpose)
        (-(k : ℂ) • (C.map Complex.ofReal)⁻¹) 0 := by
  rw [splitForm_inv C hc, ← map_ofReal_inv hc]
  ext (i | i) (j | j) <;> simp [Matrix.transpose_apply]

/-- For a real split form `[[0, C], [-Cᵀ, 0]]`: the graph is Lagrangian exactly when `CZ` is
symmetric, and then `H_P = -2 C Y`, `H_L = -2k Y C⁻ᵀ = k C⁻¹ H_P C⁻ᵀ` for the dual form
`-k K⁻¹`. -/
theorem split_symplectic_graph (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0)
    (Z : Matrix (Fin n) (Fin n) ℂ) (k : ℝ) :
    ((graphMatrix Z).transpose * (Matrix.fromBlocks 0 C (-C.transpose) 0).map Complex.ofReal * graphMatrix Z = 0 ↔
      C.map Complex.ofReal*Z = (C.map Complex.ofReal*Z).transpose) ∧
    (C.map Complex.ofReal*Z = (C.map Complex.ofReal*Z).transpose →
      kernelHermitian (Matrix.fromBlocks 0 C (-C.transpose) 0) Z =
        (-2 : ℂ) • (C.map Complex.ofReal * (Z.map Complex.im).map Complex.ofReal) ∧
      rowHermitian (-k • (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹) Z =
        (-2*(k : ℂ)) • ((Z.map Complex.im).map Complex.ofReal * C⁻¹.transpose.map Complex.ofReal) ∧
      rowHermitian (-k • (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹) Z =
        (k : ℂ) • (C⁻¹.map Complex.ofReal * kernelHermitian (Matrix.fromBlocks 0 C (-C.transpose) 0) Z * C⁻¹.transpose.map Complex.ofReal)) := by
  set Cc := C.map Complex.ofReal
  set Yc := (Z.map Complex.im).map Complex.ofReal
  have hCc : Cc.det ≠ 0 := ofReal_det_ne_zero hc
  have hu : IsUnit Cc.det := isUnit_iff_ne_zero.2 hCc
  have hCi : C⁻¹.map Complex.ofReal = Cc⁻¹ := map_ofReal_inv hc
  have hZY : Z - Z.map star = (2 * Complex.I) • Yc := sub_star_eq Z
  rw [splitForm_map]
  refine ⟨?_, fun hsym => ?_⟩
  · have := (isotropic_block_equations Z 0 Cc 0 0 0 0).1
    rw [this]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_sub, add_zero, Matrix.transpose_mul]
    constructor
    · intro h
      exact (neg_add_eq_zero).1 h
    · intro h
      rw [h, neg_add_cancel]
  · have hsymT : Cc * Z = Z.transpose * Cc.transpose := by rw [hsym, Matrix.transpose_mul]
    have hmap : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (A * B).map star = A.map star * B.map star := by
      intro A B
      ext i j
      simp [Matrix.mul_apply]
    have hCs : Cc.map star = Cc := by ext i j; simp [Cc]
    have hbar : Cc * Z.map star = (Z.map star).transpose * Cc.transpose := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map star) hsymT
      simp only [hmap, Matrix.transpose_map, hCs] at this
      exact this
    have hCiC : Cc⁻¹ * Cc = 1 := Matrix.nonsing_inv_mul _ hu
    have hbar' : Cc⁻¹ * (Z.map star).transpose = Z.map star * Cc⁻¹.transpose := by
      calc Cc⁻¹ * (Z.map star).transpose
          = Cc⁻¹ * ((Z.map star).transpose * Cc.transpose) * Cc⁻¹.transpose := by
            rw [Matrix.mul_assoc Cc⁻¹, Matrix.mul_assoc (Z.map star).transpose,
              ← Matrix.transpose_mul, hCiC, Matrix.transpose_one, Matrix.mul_one]
        _ = Z.map star * Cc⁻¹.transpose := by
            rw [← hbar, ← Matrix.mul_assoc, hCiC, Matrix.one_mul]
    have hsym' : Z * Cc⁻¹.transpose = Cc⁻¹ * Z.transpose := by
      calc Z * Cc⁻¹.transpose = Cc⁻¹ * (Cc * Z) * Cc⁻¹.transpose := by
            rw [← Matrix.mul_assoc, hCiC, Matrix.one_mul]
        _ = Cc⁻¹ * Z.transpose := by
            rw [hsymT, Matrix.mul_assoc Cc⁻¹, Matrix.mul_assoc Z.transpose,
              ← Matrix.transpose_mul, hCiC, Matrix.transpose_one, Matrix.mul_one]
    have hP : kernelHermitian (Matrix.fromBlocks 0 C (-C.transpose) 0) Z =
        (-2 : ℂ) • (Cc * Yc) := by
      rw [kernelHermitian, splitForm_map, graphMatrix_map_star, graphMatrix, graphMatrix,
        Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
      simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg]
      rw [← hsymT, ← sub_eq_add_neg, ← Matrix.mul_sub, hZY, Matrix.mul_smul, smul_smul]
      congr 1
      linear_combination 2 * Complex.I_mul_I
    have hBmap := splitDual_map C hc k
    have hL : rowHermitian (-k • (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹) Z =
        (-2*(k : ℂ)) • (Yc * Cc⁻¹.transpose) := by
      rw [rowHermitian, hBmap, quotientMatrix, Matrix.fromCols_mul_fromBlocks,
        show (Matrix.fromCols Z (1 : Matrix (Fin n) (Fin n) ℂ)).map star =
          Matrix.fromCols (Z.map star) 1 by ext i (j | j) <;> simp [Matrix.one_apply, apply_ite],
        Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
      simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul]
      rw [hbar']
      have : -((k : ℂ) • (Z.map star * Cc⁻¹.transpose)) + (k : ℂ) • (Z * Cc⁻¹.transpose) =
          (k : ℂ) • ((Z - Z.map star) * Cc⁻¹.transpose) := by
        rw [Matrix.sub_mul, smul_sub]
        abel
      rw [this, hZY, Matrix.smul_mul, smul_smul, smul_smul]
      congr 1
      linear_combination (2 * (k : ℂ)) * Complex.I_mul_I
    have hT : C⁻¹.transpose.map Complex.ofReal = Cc⁻¹.transpose := by
      rw [Matrix.transpose_map, hCi]
    rw [hT]
    refine ⟨hP, hL, ?_⟩
    rw [hL, hP, hCi, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hCiC, Matrix.one_mul,
      smul_smul, mul_comm]
end N25

section N26

/-- The weighted cross block `[[0, k], [1, 0]]`. -/
def weightedCross (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,k;1,0]

/-- The weighted rank-two form `Q(e₀, e₃) = k`, `Q(e₁, e₂) = 1`. -/
def weightedForm (k : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 (weightedCross k) (-(weightedCross k).transpose) 0

/-- The weighted Lagrangian graph `[[kμ, τ], [β, μ]]`. -/
def weightedGraph (k : ℝ) (tau mu beta : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![k*mu,tau;beta,mu]

/-- For a split form, the row plane is isotropic for the dual form `-k K⁻¹`, `k ≠ 0`, exactly when
`CZ` is symmetric. -/
private theorem split_row_isotropic {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0)
    (Z : Matrix (Fin n) (Fin n) ℂ) {k : ℝ} (hk : k ≠ 0) :
    quotientMatrix Z * ((-k • (Matrix.fromBlocks 0 C (-C.transpose) 0)⁻¹).map Complex.ofReal) *
      (quotientMatrix Z).transpose = 0 ↔
      C.map Complex.ofReal * Z = (C.map Complex.ofReal * Z).transpose := by
  rw [splitDual_map C hc k, quotientMatrix, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  set Cc := C.map Complex.ofReal
  have hu : IsUnit Cc.det := isUnit_iff_ne_zero.2 (ofReal_det_ne_zero hc)
  have hCiC : Cc⁻¹ * Cc = 1 := Matrix.nonsing_inv_mul _ hu
  have hCCi : Cc * Cc⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul]
  rw [neg_add_eq_zero, smul_right_inj (by exact_mod_cast hk : (k : ℂ) ≠ 0), Matrix.transpose_mul]
  constructor
  · intro h
    calc Cc * Z = Cc * (Z * Cc⁻¹.transpose) * Cc.transpose := by
          rw [Matrix.mul_assoc Cc, Matrix.mul_assoc Z, ← Matrix.transpose_mul, hCCi,
            Matrix.transpose_one, Matrix.mul_one]
      _ = Z.transpose * Cc.transpose := by
          rw [← h, ← Matrix.mul_assoc, hCCi, Matrix.one_mul]
  · intro h
    calc Cc⁻¹ * Z.transpose = Cc⁻¹ * (Z.transpose * Cc.transpose) * Cc⁻¹.transpose := by
          rw [Matrix.mul_assoc Cc⁻¹, Matrix.mul_assoc Z.transpose, ← Matrix.transpose_mul, hCiC,
            Matrix.transpose_one, Matrix.mul_one]
      _ = Z * Cc⁻¹.transpose := by
          rw [← h, ← Matrix.mul_assoc, hCiC, Matrix.one_mul]

/-- The weighted Lagrangian locus: both the graph and the row plane are isotropic exactly when
`Z₀₀ = k Z₁₁`, and then `Z` is uniquely `[[kμ, τ], [β, μ]]`. -/
theorem weighted_locus (k : ℝ) (hk : 0 < k) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ((graphMatrix Z).transpose*(weightedForm k).map Complex.ofReal*graphMatrix Z = 0 ↔
      Z 0 0 = (k : ℂ)*Z 1 1) ∧
    (quotientMatrix Z*((-k • (weightedForm k)⁻¹).map Complex.ofReal)*(quotientMatrix Z).transpose = 0 ↔
      Z 0 0 = (k : ℂ)*Z 1 1) ∧
    (Z 0 0 = (k : ℂ)*Z 1 1 ↔ ∃! p : ℂ × ℂ × ℂ, Z = weightedGraph k p.1 p.2.1 p.2.2) := by
  have hc : (weightedCross k).det ≠ 0 := by
    simp [weightedCross, Matrix.det_fin_two_of]
    exact hk.ne'
  have hsym : (weightedCross k).map Complex.ofReal * Z =
      ((weightedCross k).map Complex.ofReal * Z).transpose ↔ Z 0 0 = (k : ℂ) * Z 1 1 := by
    constructor
    · intro h
      have := congrFun (congrFun h 1) 0
      simp [weightedCross, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    · intro h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weightedCross, Matrix.mul_apply, Fin.sum_univ_two, h]
  refine ⟨(split_symplectic_graph _ hc Z k).1.trans hsym,
    (split_row_isotropic _ hc Z hk.ne').trans hsym, ?_⟩
  constructor
  · intro h
    refine ⟨(Z 0 1, Z 1 1, Z 1 0), ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [weightedGraph, h]
    · rintro ⟨t, m, b⟩ hp
      simp only [hp, weightedGraph, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  · rintro ⟨⟨t, m, b⟩, hp, -⟩
    simp [hp, weightedGraph]

end N26

section N27

/-- The symmetric graph `Ω = [[τ, μ], [μ, β/k]]` in the symplectic basis `(e₁, e₀/k; e₂, e₃)`. -/
def weightedSymplecticGraph (k : ℝ) (tau mu beta : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![tau,mu;mu,beta/k]

private theorem weightedCross_det {k : ℝ} (hk : 0 < k) : (weightedCross k).det ≠ 0 := by
  simp [weightedCross, Matrix.det_fin_two_of]
  exact hk.ne'

private theorem weightedCross_inv {k : ℝ} (hk : 0 < k) :
    (weightedCross k)⁻¹ = !![0, 1; 1/k, 0] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedCross, Matrix.mul_apply, Fin.sum_univ_two,
    hk.ne']

/-- In symplectic coordinates the weighted graph becomes the symmetric `Ω`, the row Hermitian
matrix is `-2k Im Ω`, and it has the inertia of the kernel Hermitian matrix. -/
theorem weighted_coordinates (k : ℝ) (hk : 0 < k) (tau mu beta : ℂ) :
    weightedGraph k tau mu beta * (!![0,1/k;1,0] : Matrix (Fin 2) (Fin 2) ℂ) =
      weightedSymplecticGraph k tau mu beta ∧
    rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta) =
      (-2*(k : ℂ)) • ((weightedSymplecticGraph k tau mu beta).map Complex.im).map Complex.ofReal ∧
    inertia (rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta)) =
      inertia (kernelHermitian (weightedForm k) (weightedGraph k tau mu beta)) := by
  have hc := weightedCross_det hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : weightedGraph k tau mu beta * (!![0,1/k;1,0] : Matrix (Fin 2) (Fin 2) ℂ) =
      weightedSymplecticGraph k tau mu beta := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedGraph, weightedSymplecticGraph, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
  have hsym : (weightedCross k).map Complex.ofReal * weightedGraph k tau mu beta =
      ((weightedCross k).map Complex.ofReal * weightedGraph k tau mu beta).transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedCross, weightedGraph, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨-, hL, hLP⟩ := (split_symplectic_graph _ hc (weightedGraph k tau mu beta) k).2 hsym
  have hCiT : (weightedCross k)⁻¹.transpose.map Complex.ofReal =
      (!![0,1/k;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [weightedCross_inv hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨h1, ?_, ?_⟩
  · rw [weightedForm, hL, hCiT, ← h1]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedGraph, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [weightedForm, hLP, inertia_pos_smul _ _ hk]
    set A : Matrix (Fin 2) (Fin 2) ℂ := (weightedCross k)⁻¹.transpose.map Complex.ofReal
    have hA : A.det ≠ 0 := by
      rw [hCiT]
      simp [Matrix.det_fin_two_of, hk.ne']
    have hAT : A.transpose = (weightedCross k)⁻¹.map Complex.ofReal := by
      rw [← Matrix.transpose_map, Matrix.transpose_transpose]
    have hAs : A.map star = A := by ext i j; simp [A]
    have := inertia_congr (kernelHermitian (Matrix.fromBlocks 0 (weightedCross k)
      (-(weightedCross k).transpose) 0) (weightedGraph k tau mu beta)) A hA
    rw [hAT, hAs] at this
    exact this

end N27

section N28

/-- The determinants `det Im Z = -tD` and `det Im Ω = tD/k`. -/
theorem weighted_determinants (k : ℝ) (hk : 0 < k) (tau mu beta : ℂ) (ht : tau.im ≠ 0) :
    ((weightedGraph k tau mu beta).map Complex.im).det =
      -tau.im*(beta.im-k*mu.im^2/tau.im) ∧
    ((weightedSymplecticGraph k tau mu beta).map Complex.im).det =
      tau.im*(beta.im-k*mu.im^2/tau.im)/k := by
  have hk0 : k ≠ 0 := hk.ne'
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [weightedGraph]
    field_simp
    ring
  · rw [Matrix.det_fin_two]
    simp [weightedSymplecticGraph, Complex.div_ofReal_im]
    field_simp

/-- Completing the square `t x² + 2mxy + (b/k) y² = t (x + (m/t) y)² + (D/k) y²`. -/
theorem weighted_complete_square (k t m b x y : ℝ) (hk : k ≠ 0) (ht : t ≠ 0) :
    t*x^2+2*m*x*y+(b/k)*y^2 = t*(x+(m/t)*y)^2+((b-k*m^2/t)/k)*y^2 := by
  field_simp
  ring

/-- Real congruence of a real matrix preserves the inertia of its complexification. -/
private theorem inertia_real_congr {n : ℕ} (S A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    inertia ((A.transpose * S * A).map Complex.ofReal) = inertia (S.map Complex.ofReal) := by
  have hAs : (A.map Complex.ofReal).map star = A.map Complex.ofReal := by ext i j; simp
  have := inertia_congr (S.map Complex.ofReal) (A.map Complex.ofReal) (ofReal_det_ne_zero hA)
  rwa [hAs, ← Matrix.transpose_map, ← map_ofReal_mul, ← map_ofReal_mul] at this

/-- The inertia of a nondegenerate real diagonal matrix counts its signs. -/
private theorem inertia_real_diagonal {n : ℕ} (e : Fin n → ℝ) (he : ∀ j, e j ≠ 0) :
    inertia ((Matrix.diagonal e).map Complex.ofReal) =
      (Fintype.card {j // 0 < e j}, Fintype.card {j // e j < 0}) := by
  let sc : Fin n → ℝ := fun j => (Real.sqrt |e j|)⁻¹
  have hsc : ∀ j, sc j ≠ 0 := fun j => inv_ne_zero (Real.sqrt_pos.2 (abs_pos.2 (he j))).ne'
  let d : Fin n → ℝ := fun j => if 0 < e j then 1 else -1
  have hd : ∀ j, d j = 1 ∨ d j = -1 ∨ d j = 0 := by
    intro j; simp only [d]; split_ifs <;> simp
  have hscd : ∀ j, sc j * e j * sc j = d j := by
    intro j
    simp only [sc, d]
    rcases lt_or_gt_of_ne (he j) with h | h
    · rw [if_neg (not_lt.2 h.le), abs_of_neg h]
      have h1 : Real.sqrt (-e j) ^ 2 = -e j := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt (-e j) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      field_simp
      nlinarith
    · rw [if_pos h, abs_of_pos h]
      have h1 : Real.sqrt (e j) ^ 2 = e j := Real.sq_sqrt h.le
      have h2 : Real.sqrt (e j) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      field_simp
      nlinarith
  have hA : (Matrix.diagonal sc).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hsc j
  have hcong : (Matrix.diagonal sc).transpose * Matrix.diagonal e * Matrix.diagonal sc =
      Matrix.diagonal d := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    exact hscd j
  rw [← inertia_real_congr _ _ hA, hcong]
  have hmap : (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal fun j => (d j : ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hmap, inertia_diagonal d hd, Prod.mk.injEq]
  constructor
  · refine Fintype.card_congr (Equiv.subtypeEquivRight (p := fun j => d j = 1)
      (q := fun j => 0 < e j) fun j => ?_)
    simp only [d]
    split_ifs with h <;> norm_num [h]
  · refine Fintype.card_congr (Equiv.subtypeEquivRight (p := fun j => d j = -1)
      (q := fun j => e j < 0) fun j => ?_)
    simp only [d]
    split_ifs with h
    · norm_num; linarith
    · simp only [true_iff]
      exact lt_of_le_of_ne (not_lt.1 h) (he j)

private theorem card_fin_two_pos (e : Fin 2 → ℝ) :
    Fintype.card {j // 0 < e j} = (if 0 < e 0 then 1 else 0) + (if 0 < e 1 then 1 else 0) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]

private theorem card_fin_two_neg (e : Fin 2 → ℝ) :
    Fintype.card {j // e j < 0} = (if e 0 < 0 then 1 else 0) + (if e 1 < 0 then 1 else 0) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]

/-- The complete sign dictionary of the weighted rank-two chart for `Im τ ≠ 0`. -/
theorem weighted_sign_dictionary (k : ℝ) (hk : 0 < k) (tau mu beta : ℂ) (ht : tau.im ≠ 0) :
    let D := beta.im-k*mu.im^2/tau.im
    let H := rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta)
    (Function.Bijective (realQuotient (weightedGraph k tau mu beta)) ↔ D ≠ 0) ∧
    (tau.im < 0 → 0 < D → inertia H = (1,1)) ∧
    (0 < tau.im → D < 0 → inertia H = (1,1)) ∧
    (tau.im < 0 → D < 0 → inertia H = (2,0)) ∧
    (0 < tau.im → 0 < D → inertia H = (0,2)) := by
  intro D H
  have hk0 : k ≠ 0 := hk.ne'
  obtain ⟨hdet, -⟩ := weighted_determinants k hk tau mu beta ht
  -- `Im Ω` is congruent to `diag(t, D/k)`
  set S : Matrix (Fin 2) (Fin 2) ℝ := (weightedSymplecticGraph k tau mu beta).map Complex.im
  have hS : S = !![tau.im, mu.im; mu.im, beta.im/k] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, weightedSymplecticGraph, Complex.div_ofReal_im]
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(mu.im/tau.im); 0, 1]
  have hP : P.det ≠ 0 := by simp [P, Matrix.det_fin_two_of]
  have hPS : P.transpose * S * P = Matrix.diagonal ![tau.im, D/k] := by
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, D]
    all_goals field_simp
    all_goals ring
  have hHeq : H = ((-2*k : ℝ) : ℂ) • S.map Complex.ofReal := by
    rw [show H = rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta) from rfl,
      (weighted_coordinates k hk tau mu beta).2.1]
    push_cast
    rfl
  have hSherm : (S.map Complex.ofReal).IsHermitian := by
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hinH : D ≠ 0 → inertia H =
      ((if tau.im < 0 then 1 else 0) + (if D/k < 0 then 1 else 0),
        (if 0 < tau.im then 1 else 0) + (if 0 < D/k then 1 else 0)) := by
    intro hD
    have he : ∀ j, ![tau.im, D/k] j ≠ 0 := by
      intro j
      fin_cases j
      · exact ht
      · exact div_ne_zero hD hk0
    rw [hHeq, (inertia_scaling _ hSherm (-2*k)).2 (by linarith), ← inertia_real_congr S P hP, hPS,
      inertia_real_diagonal _ he, card_fin_two_pos, card_fin_two_neg]
    rfl
  have hDk : ∀ {D' : ℝ}, (0 < D'/k ↔ 0 < D') ∧ (D'/k < 0 ↔ D' < 0) := fun {D'} =>
    ⟨div_pos_iff_of_pos_right hk, by rw [div_lt_iff₀ hk, zero_mul]⟩
  refine ⟨?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [(real_transversality _).2.2, hdet]
    simp only [neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, ht, false_or]
    rfl
  · rw [hinH h2.ne']
    simp [h1, hDk.1.2 h2, not_lt.2 h1.le, not_lt.2 (hDk.1.2 h2).le]
  · rw [hinH h2.ne]
    simp [h1, hDk.2.2 h2, not_lt.2 h1.le, not_lt.2 (hDk.2.2 h2).le]
  · rw [hinH h2.ne]
    simp [h1, hDk.2.2 h2, not_lt.2 h1.le, not_lt.2 (hDk.2.2 h2).le]
  · rw [hinH h2.ne']
    simp [h1, hDk.1.2 h2, not_lt.2 h1.le, not_lt.2 (hDk.1.2 h2).le]

/-- On `Im τ = 0` real transversality is `Im μ ≠ 0`, and then both signatures are `(1, 1)`. -/
theorem weighted_zero_t (k : ℝ) (hk : 0 < k) (tau mu beta : ℂ) (ht : tau.im = 0) :
    (Function.Bijective (realQuotient (weightedGraph k tau mu beta)) ↔ mu.im ≠ 0) ∧
    (mu.im ≠ 0 → inertia (rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta)) = (1,1)) := by
  have hk0 : k ≠ 0 := hk.ne'
  refine ⟨?_, fun hm => ?_⟩
  · rw [(real_transversality _).2.2, Matrix.det_fin_two]
    simp [weightedGraph, ht, hk0]
  · set S : Matrix (Fin 2) (Fin 2) ℝ := (weightedSymplecticGraph k tau mu beta).map Complex.im
    have hS : S = !![0, mu.im; mu.im, beta.im/k] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, weightedSymplecticGraph, Complex.div_ofReal_im, ht]
    set c := beta.im / k
    set a := (1 - c) / (2 * mu.im)
    set A : Matrix (Fin 2) (Fin 2) ℝ := !![a, -c/mu.im - a; 1, 1]
    have hA : A.det ≠ 0 := by
      have : A.det = 1 / mu.im := by
        simp only [A, Matrix.det_fin_two_of, a]
        field_simp
        ring
      rw [this]
      exact one_div_ne_zero hm
    have hcong : A.transpose * S * A = Matrix.diagonal ![1, -1] := by
      rw [hS]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, a]
      all_goals field_simp
      all_goals ring
    have hSherm : (S.map Complex.ofReal).IsHermitian := by
      rw [hS]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    have hHeq : rowHermitian (-k • (weightedForm k)⁻¹) (weightedGraph k tau mu beta) =
        ((-2*k : ℝ) : ℂ) • S.map Complex.ofReal := by
      rw [(weighted_coordinates k hk tau mu beta).2.1]
      push_cast
      rfl
    have he : ∀ j, (![1, -1] : Fin 2 → ℝ) j ≠ 0 := by
      intro j; fin_cases j <;> norm_num
    rw [hHeq, (inertia_scaling _ hSherm (-2*k)).2 (by linarith), ← inertia_real_congr S A hA,
      hcong, inertia_real_diagonal _ he, card_fin_two_pos, card_fin_two_neg]
    norm_num

end N28

end HolomorphicGraph

namespace PeriodLinearAlgebra

/-- A complex matrix is surjective exactly when its transpose is injective. -/
private theorem mulVec_surjective_iff_transpose_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    Function.Surjective A.mulVec ↔ Function.Injective Aᵀ.mulVec := by
  have hs : Function.Surjective A.mulVec ↔ A.rank = Fintype.card m := by
    rw [Matrix.rank, ← Matrix.coe_mulVecLin, ← LinearMap.range_eq_top]
    constructor
    · intro h; rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fintype_fun_eq_card]
  have hi : Function.Injective Aᵀ.mulVec ↔ Aᵀ.rank = Fintype.card m := by
    rw [Matrix.rank, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot]
    have := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    constructor
    · intro h; rw [h, finrank_bot] at this; omega
    · intro h
      apply Submodule.finrank_eq_zero.mp
      omega
  rw [hs, hi, Matrix.rank_transpose]

/-- Transversality tests for a surjective period matrix `Π : ℂ^{2r} → ℂ^r` with kernel `P` and
row space `L = Π^T ℂ^r`: restricted to real vectors `Π` is a real-linear isomorphism iff
`P ∩ conj P = 0`, iff `L ∩ conj L = 0`. -/
theorem real_kernel_row_transversality {r : ℕ}
    (piq : Matrix (Fin r) (Fin (2*r)) ℂ) (hpiq : Function.Surjective piq.mulVec) :
    (Function.Bijective (fun x : Fin (2*r) → ℝ => piq.mulVec (fun i => (x i : ℂ))) ↔
      ∀ x : Fin (2*r) → ℂ, piq.mulVec x = 0 → piq.mulVec (star x) = 0 → x = 0) ∧
    ((∀ x : Fin (2*r) → ℂ, piq.mulVec x = 0 → piq.mulVec (star x) = 0 → x = 0) ↔
      ∀ x ∈ piq.transpose.toLin'.range, star x ∈ piq.transpose.toLin'.range → x = 0) := by
  -- the conjugate matrix computes the conjugated kernel equation
  have hconj : ∀ x : Fin (2*r) → ℂ,
      (piq.map star).mulVec x = star (piq.mulVec (star x)) := by
    intro x; ext i
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hconjT : ∀ c : Fin r → ℂ,
      (piq.map star)ᵀ.mulVec c = star (piqᵀ.mulVec (star c)) := by
    intro c; ext i
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  set M : Matrix (Fin r ⊕ Fin r) (Fin (2*r)) ℂ := Matrix.fromRows piq (piq.map star) with hM
  -- condition (A) is injectivity of the stacked matrix
  have hA : (∀ x : Fin (2*r) → ℂ, piq.mulVec x = 0 → piq.mulVec (star x) = 0 → x = 0) ↔
      Function.Injective M.mulVec := by
    rw [show Function.Injective M.mulVec ↔ Function.Injective M.mulVecLin from Iff.rfl,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    simp only [Matrix.coe_mulVecLin, hM, Matrix.fromRows_mulVec]
    constructor
    · intro h x hx
      have h1 : piq.mulVec x = 0 := by
        ext i; simpa using congrFun hx (Sum.inl i)
      have h2 : (piq.map star).mulVec x = 0 := by
        ext i; simpa using congrFun hx (Sum.inr i)
      refine h x h1 ?_
      rw [hconj] at h2
      simpa using congrArg star h2
    · intro h x h1 h2
      apply h x
      rw [hconj, h1, h2]
      ext (i | i) <;> simp
  -- the real map is bijective iff injective, and injective iff condition (A)
  have hreal : Function.Bijective (fun x : Fin (2*r) → ℝ => piq.mulVec (fun i => (x i : ℂ))) ↔
      ∀ x : Fin (2*r) → ℂ, piq.mulVec x = 0 → piq.mulVec (star x) = 0 → x = 0 := by
    let f : (Fin (2*r) → ℝ) →ₗ[ℝ] (Fin r → ℂ) :=
      (piq.mulVecLin.restrictScalars ℝ).comp
        (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
    have hf : ∀ x, f x = piq.mulVec (fun i => (x i : ℂ)) := fun x => rfl
    have hdim : Module.finrank ℝ (Fin (2*r) → ℝ) = Module.finrank ℝ (Fin r → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]; ring
    have hbij : Function.Bijective f ↔ Function.Injective f :=
      ⟨fun h => h.1, fun h => ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 h⟩⟩
    have hfun : (fun x : Fin (2*r) → ℝ => piq.mulVec (fun i => (x i : ℂ))) = f := funext fun x => (hf x).symm
    rw [hfun, hbij, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    constructor
    · intro h x h1 h2
      -- real and imaginary parts of `x` lie in the real kernel
      have hre : ∀ i, (((x i).re : ℝ) : ℂ) = (x i + star (x i)) / 2 := by
        intro i; apply Complex.ext <;> simp
      have him : ∀ i, (((x i).im : ℝ) : ℂ) = (x i - star (x i)) / (2 * Complex.I) := by
        intro i; apply Complex.ext <;> simp [Complex.div_re, Complex.div_im]; ring
      have hsum : ∀ (a b : ℂ), piq.mulVec (fun i => a * x i + b * star (x i)) = 0 := by
        intro a b
        have : (fun i => a * x i + b * star (x i)) = a • x + b • star x := by
          ext i; simp
        rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
        simp
      have h0re : (fun i => (x i).re) = 0 := by
        apply h; rw [hf]
        have : (fun i => (((fun i => (x i).re) i : ℝ) : ℂ)) =
            fun i => (1/2 : ℂ) * x i + (1/2 : ℂ) * star (x i) := by
          ext i; simp only [hre]; ring
        rw [this, hsum]
      have h0im : (fun i => (x i).im) = 0 := by
        apply h; rw [hf]
        have : (fun i => (((fun i => (x i).im) i : ℝ) : ℂ)) =
            fun i => (1 / (2 * Complex.I)) * x i + (-1 / (2 * Complex.I)) * star (x i) := by
          ext i; simp only [him]; ring
        rw [this, hsum]
      ext i
      apply Complex.ext
      · simpa using congrFun h0re i
      · simpa using congrFun h0im i
    · intro h x hx
      rw [hf] at hx
      have hx' := h (fun i => (x i : ℂ)) hx (by
        have : star (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
          ext i; simp
        rw [this]; exact hx)
      ext i
      have := congrFun hx' i
      simpa using this
  refine ⟨hreal, ?_⟩
  -- condition (B) is injectivity of the transposed stacked matrix
  have hinjT : Function.Injective piqᵀ.mulVec :=
    (mulVec_surjective_iff_transpose_injective piq).1 hpiq
  have hinjT' : Function.Injective (piq.map star)ᵀ.mulVec := by
    intro a b hab
    rw [hconjT, hconjT] at hab
    have := hinjT (star_injective hab)
    exact star_injective this
  have hB : (∀ x ∈ piq.transpose.toLin'.range, star x ∈ piq.transpose.toLin'.range → x = 0) ↔
      Function.Injective Mᵀ.mulVec := by
    rw [hM, Matrix.transpose_fromRows, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      LinearMap.ker_eq_bot']
    constructor
    · intro h v hv
      simp only [Matrix.coe_mulVecLin] at hv
      rw [← Sum.elim_comp_inl_inr v, Matrix.fromCols_mulVec_sumElim] at hv
      set a := v ∘ Sum.inl
      set c := v ∘ Sum.inr
      have hac : piqᵀ *ᵥ a = -((piq.map star)ᵀ *ᵥ c) := eq_neg_of_add_eq_zero_left hv
      have hx := h (piqᵀ.mulVec a) ⟨a, rfl⟩ ⟨star (-c), by
        rw [Matrix.toLin'_apply, hac, hconjT, star_neg, star_neg, star_star, Matrix.mulVec_neg]⟩
      have ha : a = 0 := hinjT (by rw [hx, Matrix.mulVec_zero])
      have hc : c = 0 := hinjT' (by
        rw [ha, Matrix.mulVec_zero, zero_add] at hv; rw [hv, Matrix.mulVec_zero])
      rw [← Sum.elim_comp_inl_inr v]
      change Sum.elim a c = 0
      rw [ha, hc]; ext (i | i) <;> rfl
    · intro h x ⟨a, ha⟩ ⟨b, hb⟩
      rw [Matrix.toLin'_apply] at ha hb
      have hv : (Matrix.fromCols piqᵀ (piq.map star)ᵀ).mulVecLin (Sum.elim a (-star b)) = 0 := by
        rw [Matrix.coe_mulVecLin, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_neg, hconjT,
          star_star, hb, ha, star_star, add_neg_cancel]
      have := h _ hv
      have ha0 : a = 0 := by
        ext i; simpa using congrFun this (Sum.inl i)
      rw [← ha, ha0, Matrix.mulVec_zero]
  -- injectivity of `M` and of `Mᵀ` agree since `M` is square in dimension
  have hsq : Function.Injective M.mulVec ↔ Function.Injective Mᵀ.mulVec := by
    rw [← mulVec_surjective_iff_transpose_injective M, ← Matrix.coe_mulVecLin]
    apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    simp [Module.finrank_fintype_fun_eq_card]; ring
  rw [hA, hB, hsq]

end PeriodLinearAlgebra

namespace PeriodLinearAlgebra

/-- An anti-symplectic real change of basis `S` (`Sᵀ Q S = -Q`) also satisfies
`S⁻ᵀ Q S⁻¹ = -Q`, and it reverses the sign of the Hermitian form `i · x ⬝ Q ȳ` of the
alternating form `Q`. -/
theorem antisymplectic_hermitian {n : ℕ}
    (Q S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.det ≠ 0) (hQ : Q.transpose = -Q) (hn : Q.det ≠ 0)
    (hanti : S.transpose*Q*S = -Q) (x y : Fin n → ℂ) :
    S⁻¹.transpose*Q*S⁻¹ = -Q ∧
    Complex.I * dotProduct ((S.map Complex.ofReal).mulVec x)
      ((Q.map Complex.ofReal).mulVec (star ((S.map Complex.ofReal).mulVec y))) =
      -(Complex.I * dotProduct x ((Q.map Complex.ofReal).mulVec (star y))) := by
  constructor
  · have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
    have h1 : S⁻¹.transpose * S.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
    calc S⁻¹.transpose * Q * S⁻¹
        = S⁻¹.transpose * (-(S.transpose * Q * S)) * S⁻¹ := by rw [hanti, neg_neg]
      _ = -((S⁻¹.transpose * S.transpose) * Q * (S * S⁻¹)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -Q := by rw [h1, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]
  · rw [HolomorphicGraph.real_change_conjugation, ← HolomorphicGraph.transported_pairing, hanti]
    have hm : (-Q).map Complex.ofReal = -(Q.map Complex.ofReal) := by
      ext i j; simp
    rw [hm, Matrix.neg_mulVec, dotProduct_neg, mul_neg]

end PeriodLinearAlgebra
