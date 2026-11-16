/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Hopf.Proof.LCP.AnalyticFillings

/-!
# Deck-coherent markings of diagonal-quotient fibres

Generic lemma for the textbook fibre marking of a bundle obtained as a diagonal quotient.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology

namespace DiagonalQuotient

variable {G B F : Type*} [Group G] [MulAction G B] [MulAction G F]
  [TopologicalSpace B] [TopologicalSpace F]

/-- The point of the quotient fibre represented by `(b,f)`. -/
def markedFibrePoint
    (_hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B) (f : F) :
    projection G B F ⁻¹' {baseQuotient G B b} :=
  ⟨fibreInclusion G B F b f, rfl⟩

variable [ContinuousConstSMul G F]

/-- Regard a point of the fibre marked by `b` as a point of the definitionally same quotient
fibre marked by `g • b`. -/
def rebaseFibrePoint
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (g : G) (b : B)
    (x : projection G B F ⁻¹' {baseQuotient G B b}) :
    projection G B F ⁻¹' {baseQuotient G B (g • b)} :=
  ⟨x.1, by simpa only [hq.map_smul] using x.2⟩

omit [TopologicalSpace F] [ContinuousConstSMul G F] in
/-- The same diagonal-quotient point, represented after acting on both the lift and the fibre
coordinate. -/
@[simp]
theorem rebaseFibrePoint_markedFibrePoint
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (g : G) (b : B) (f : F) :
    rebaseFibrePoint hq g b (markedFibrePoint hq b f) =
      markedFibrePoint hq (g • b) (g • f) := by
  apply Subtype.ext
  simpa [rebaseFibrePoint, markedFibrePoint, fibreInclusion] using
    (quotient_smul G B F g (b, f)).symm

/-- The canonical marking at a lift sends the class represented at that lift back to its fibre
coordinate. -/
@[simp]
theorem fibreHomeomorphOver_markedFibrePoint
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B) (f : F) :
    fibreHomeomorphOver hq b (markedFibrePoint hq b f) = f := by
  let y : patch hq b × F :=
    (⟨baseQuotient G B b, baseQuotient_mem_patch hq b⟩, f)
  let z : projection G B F ⁻¹' (patch hq b : Set (BaseSpace G B)) :=
    ⟨fibreInclusion G B F b f, baseQuotient_mem_patch hq b⟩
  have hpoint : z = (patchHomeomorph hq b).symm y := by
    apply Subtype.ext
    change fibreInclusion G B F b f = patchMap hq b y
    simp [y, fibreInclusion, patchMap, baseLocalInverse]
  have heval : patchHomeomorph hq b z = y := by
    rw [hpoint]
    exact (patchHomeomorph hq b).apply_symm_apply y
  change (patchHomeomorph hq b z).2 = f
  rw [heval]

/-- Exact deck coherence of the canonical fibre markings.  For the left action convention on
the diagonal quotient, changing the lift from `b` to `g • b` changes the fibre coordinate by the
same left action of `g`. -/
theorem fibreHomeomorphOver_rebaseFibrePoint
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (g : G) (b : B)
    (x : projection G B F ⁻¹' {baseQuotient G B b}) :
    fibreHomeomorphOver hq (g • b) (rebaseFibrePoint hq g b x) =
      g • fibreHomeomorphOver hq b x := by
  let f := fibreHomeomorphOver hq b x
  have hx : x = markedFibrePoint hq b f := by
    apply (fibreHomeomorphOver hq b).injective
    rw [fibreHomeomorphOver_markedFibrePoint]
  rw [hx, rebaseFibrePoint_markedFibrePoint,
    fibreHomeomorphOver_markedFibrePoint]
  rw [fibreHomeomorphOver_markedFibrePoint]

end DiagonalQuotient
