/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.CompactOrbitSheet
import Lib.Geometry.Complex.Toric.OrbitStrata
import Center.Native.Complex.NativeRealization

/-!
# The conifold edge of the native filling

The signed action `T_m` of the corrected native filling is the corrected toric action of `-m`
(`signedAction`, `signedAction_original`); its units are `exp (2πi C(q) m)` with the full cusp
correction `C(q)` (`signedAction_units`), each `T_m` is a biholomorphism with inverse `T_{-m}`, the
action has finite returns between compact sets and acts freely (`correctedAction_hypotheses`).
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix
set_option autoImplicit false

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.Complex _root_.ComplexGeometry
 def signedAction (c : ℂ) (hc : AdmissibleConstant c) (C : C5CorrectedFilling c hc)
    (m : Fin 2 → ℤ) :
    ToricTube nativeSmoothFan nativeFanHeightOne C.radius ≃ₜ
      ToricTube nativeSmoothFan nativeFanHeightOne C.radius :=
    correctedToricAction nativeSmoothFan nativeFanHeightOne _root_.Center.Native.B₀ nativeFanShears
      C.radius (nativeRestrictedUnits c hc C.radius C.smaller.le) (-m)
 theorem signedAction_original (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m : Fin 2 → ℤ)
    (x : ToricTube nativeSmoothFan nativeFanHeightOne C.radius) :
    letI := nativeFilledToricAction c hc C.radius C.smaller.le
    signedAction c hc C m x = (Multiplicative.ofAdd (-m)) • x := by rfl
 theorem correctedAction_hypotheses (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) :
    (∀ m : Fin 2 → ℤ,
      Bihol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts
        (toricTubeAtlas nativeSmoothFan nativeFanHeightOne C.radius).charts (signedAction c hc C m)) ∧
    (∀ m x, (signedAction c hc C m).symm x = signedAction c hc C (-m) x) ∧
    (∀ K L : Set (ToricTube nativeSmoothFan nativeFanHeightOne C.radius),
      IsCompact K → IsCompact L →
      {m : Fin 2 → ℤ | ((signedAction c hc C m) '' K ∩ L).Nonempty}.Finite) ∧
    (∀ m x, signedAction c hc C m x = x → m = 0) := by
  let _ := nativeFilledToricAction c hc C.radius C.smaller.le
  refine ⟨fun m => correctedToricAction_biholomorphic _ _ _ _ _ _ _, fun m x => ?_, fun K L hK hL => ?_,
    fun m x hx => ?_⟩
  · show (correctedToricAction _ _ _ _ _ _ (-m)).symm x = correctedToricAction _ _ _ _ _ _ (-(-m)) x
    exact (correctedToricAction_laws _ _ _ _ _ _ (-m) 0 x).2.2.1
  · have hpd := C.proper_action
    have hfin := hpd.finite_disjoint_inter_image hK hL
    have e : {m : Fin 2 → ℤ | ((signedAction c hc C m) '' K ∩ L).Nonempty} =
        (fun m : Fin 2 → ℤ => Multiplicative.ofAdd (-m)) ⁻¹'
          {γ : Multiplicative (Fin 2 → ℤ) | ((γ • ·) '' K ∩ L).Nonempty} := by
      ext m
      simp only [mem_ofPred_eq, mem_preimage]
      have : (signedAction c hc C m : _ → _) = fun x => (Multiplicative.ofAdd (-m)) • x :=
        funext (signedAction_original c hc C m)
      rw [this]
    rw [e]
    exact hfin.preimage (fun a _ b _ h => by simpa using h)
  · have hfree := C.free
    have h1 : (Multiplicative.ofAdd (-m)) • x = (1 : Multiplicative (Fin 2 → ℤ)) • x := by
      rw [← signedAction_original, one_smul]; exact hx
    have h2 := hfree.right_cancel' _ _ x h1
    simpa using h2
 theorem signedAction_units (c : ℂ) (hc : AdmissibleConstant c)
    (C : C5CorrectedFilling c hc) (m : Fin 2 → ℤ) (q : ℂ) (j : Fin 2) :
    (nativeRestrictedUnits c hc C.radius C.smaller.le).value (-m) q j =
      Complex.exp (2*Real.pi*Complex.I*(nativeCuspCorrection c q).mulVec
        (fun k => (m k : ℂ)) j) := by
  show cuspUnit (nativeCuspPeriodData c hc) (-m) q j = _
  rw [cuspUnit]
  have e : (fun i => (((-m) i : ℤ) : ℂ)) = -(fun k => (m k : ℂ)) := by funext i; simp
  rw [e, Matrix.mulVec_neg]
  congr 1
  show -2 * ↑Real.pi * Complex.I * -((nativeCuspCorrection c q).mulVec fun k => (m k : ℂ)) j = _
  ring
 theorem signedAction_label (m : Fin 2 → ℤ) :
    _root_.Center.Native.B₀.mulVec (-m) = -_root_.Center.Native.B₀.mulVec m := Matrix.mulVec_neg _ _
end Center.Native.Complex.ConifoldEdge
