/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CoreAH1LocalSystem.DiagonalQuotientFibreMarking

/-!
# Fibre markings along one diagonal-quotient product patch

The product coordinate in a quotient patch is the canonical fibre marking based at the local
lift selected by that patch.  This is generic point-set topology for diagonal quotients.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology

namespace DiagonalQuotient

variable {G B F : Type*} [Group G] [MulAction G B] [MulAction G F]
  [TopologicalSpace B] [TopologicalSpace F] [ContinuousConstSMul G F]

/-- The lift of a point of a quotient patch selected by its local inverse. -/
def localLiftInPatch
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B)
    (q : patch hq b) : B :=
  baseLocalInverse hq b q

theorem localLiftInPatch_baseQuotient
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B)
    (q : patch hq b) :
    baseQuotient G B (localLiftInPatch hq b q) = q.1 :=
  baseQuotient_localInverse hq b q.2

/-- A point of the fibre over a patch point, viewed in the total patch domain. -/
def fibrePointInPatch
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B)
    (q : patch hq b) (x : projection G B F ⁻¹' {q.1}) :
    projection G B F ⁻¹' (patch hq b : Set _) :=
  ⟨x.1, by
    change projection G B F x.1 ∈ patch hq b
    rw [Set.mem_singleton_iff.mp x.2]
    exact q.2⟩

/-- Reindex the same fibre point by the local lift selected by the patch. -/
def fibrePointAtLocalLift
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B)
    (q : patch hq b) (x : projection G B F ⁻¹' {q.1}) :
    projection G B F ⁻¹' {baseQuotient G B (localLiftInPatch hq b q)} :=
  ⟨x.1, by rw [localLiftInPatch_baseQuotient hq b q]; exact x.2⟩

/-- On each fibre in a quotient patch, the patch coordinate equals the canonical marking based
at the local lift selected by that patch. -/
theorem patchHomeomorph_fibre_coordinate
    (hq : IsQuotientCoveringMap (baseQuotient G B) G) (b : B)
    (q : patch hq b) (x : projection G B F ⁻¹' {q.1}) :
    (patchHomeomorph hq b (fibrePointInPatch hq b q x)).2 =
      fibreHomeomorphOver hq (localLiftInPatch hq b q)
        (fibrePointAtLocalLift hq b q x) := by
  let z := localLiftInPatch hq b q
  let y := fibrePointAtLocalLift hq b q x
  let f := fibreHomeomorphOver hq z y
  have hy : y = markedFibrePoint hq z f := by
    apply (fibreHomeomorphOver hq z).injective
    simp [f]
  have hp : fibrePointInPatch hq b q x =
      (patchHomeomorph hq b).symm (q, f) := by
    apply Subtype.ext
    change x.1 = patchMap hq b (q, f)
    change x.1 = fibreInclusion G B F z f
    exact congrArg Subtype.val hy
  rw [hp, (patchHomeomorph hq b).apply_symm_apply]

end DiagonalQuotient
