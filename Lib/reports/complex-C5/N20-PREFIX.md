# Checked relative deformation constructions

Superseded 2026-10-29 (fourth seat): this material is in the library at `e4d5133b`
(`Lib/Geometry/Complex/Cusp/RelativeDeformation.lean`, with the supplier patch applied to
`Filling.lean` and `Uniformization.lean`); the archive below is kept as the record of the
third seat's checked prefix.

Resumed 2026-10-29 (third seat: N20; N21 retired by C08).
Model and effort: codex (xhigh).

This is reproducible proof material for the unfinished N20 boundary. It does not
contain `relative_filled_deformation`. No declaration below is imported by the
library, and the hypotheses of `endpoint_comparison` are not new assumptions for
N20. Its prescribed field still has to be constructed.

The supplier patch applies to `08ebbd57c28d2b066133972572b6c00aaa2ee8b3`.
It factors existing C5 covering and chart proofs without changing the original
public declarations. The two Lean blocks are independent scratch modules that
import those patched suppliers. `RelativeWorking.lean` contains the reconstructed
normal-crossing family, fibre comparisons, crossing-order proof, conditional K5
endpoint adapter, and invariant-field descent. `AnnularField.lean` contains the
smooth logarithmic velocity, the exact real-period derivative, and equivariance
of the finite torus transport. Both were checked with the seat wrapper; the
stdout blocks are the successful final checks.

To resume in a permitted worktree and scratch directory, extract each named
fenced block verbatim, apply it with `git apply --unidiff-zero suppliers.patch`, build
`Lib.Geometry.Complex.Cusp.Uniformization`, then check the two Lean files through
the new seat's guarded wrapper, one command at a time. Do not add either scratch
module to the library until the complete N20 boundary is proved. The current
branch's mathematical sources equal `08ebbd57`; the receipt is the only change.

The continuation details and proposed public helper inventory are in
`COMPLEX-C5-STAGE6.md`, third-seat section. The two frozen definition binders were
compared textually against the ledger before this archive was written; both match.
The absent main theorem has no completed signature or closure check.

## suppliers.patch

SHA-256: `4cc39109a68b5da4f2f9ab258e9aaade6b9b53cebd73f0357029c77dc9029b28`.

```diff
diff --git a/Lib/Geometry/Complex/Cusp/Filling.lean b/Lib/Geometry/Complex/Cusp/Filling.lean
index 4b130460..1f2eecea 100644
--- a/Lib/Geometry/Complex/Cusp/Filling.lean
+++ b/Lib/Geometry/Complex/Cusp/Filling.lean
@@ -1828,6 +1828,11 @@ private def openMk (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ :
-private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
-    (hR : RadiusBound P C ρ ε) :
-    letI := openAction P C ρ hR.le_radius ε
-    IsQuotientCoveringMap (openMk P C ρ hR.le_radius ε) (Multiplicative (Fin g → ℤ)) := by
-  let _ := jointAction P C ρ hR.le_radius ε
-  let _ := openAction P C ρ hR.le_radius ε
+private theorem openMk_covering_of_action [Countable ι] (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
+    (hfree : ∀ a ∈ Set.Icc (-ε) (1+ε),
+      letI := correctedAction P (scaledCorrection C a) ρ hρ
+      IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ))
+    (hproper : letI := jointAction P C ρ hρ ε
+      ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
+        (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε))) :
+    letI := openAction P C ρ hρ ε
+    IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ)) := by
+  let _ := jointAction P C ρ hρ ε
+  let _ := openAction P C ρ hρ ε
@@ -1836,2 +1841,2 @@ private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Corre
-  have hcJ := joint_continuousConstSMul P C ρ hR.le_radius ε
-  have hpJ := joint_properly_discontinuous P C hR
+  have hcJ := joint_continuousConstSMul P C ρ hρ ε
+  have hpJ := hproper
@@ -1863,2 +1868,2 @@ private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Corre
-    obtain ⟨-, hfr⟩ := slice_properly_discontinuous P C hR ha
-    let _ := correctedAction P (scaledCorrection C w.2.val) ρ hR.le_radius
+    have hfr := hfree w.2.val ha
+    let _ := correctedAction P (scaledCorrection C w.2.val) ρ hρ
@@ -1868 +1873 @@ private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Corre
-  have hq : Topology.IsQuotientMap (openMk P C ρ hR.le_radius ε) := by
+  have hq : Topology.IsQuotientMap (openMk P C ρ hρ ε) := by
@@ -1875 +1880 @@ private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Corre
-      have : openMk P C ρ hR.le_radius ε '' U = Subtype.val ⁻¹'
+      have : openMk P C ρ hρ ε '' U = Subtype.val ⁻¹'
@@ -1897,0 +1903,8 @@ private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Corre
+private theorem openMk_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g) {ρ ε : ℝ}
+    (hR : RadiusBound P C ρ ε) :
+    letI := openAction P C ρ hR.le_radius ε
+    IsQuotientCoveringMap (openMk P C ρ hR.le_radius ε) (Multiplicative (Fin g → ℤ)) := by
+  exact openMk_covering_of_action P C ρ hR.le_radius ε
+    (fun _ ha => (slice_properly_discontinuous P C hR ha).2)
+    (joint_properly_discontinuous P C hR)
+
@@ -1929,0 +1943,11 @@ private theorem open_smul_smooth (P : PeriodicFan g ι) (C : Correction g) (ρ :
+/-- Smooth quotient charts for a covering of the open parameter interval. -/
+@[instance_reducible]
+private def jointChartsOfCovering (P : PeriodicFan g ι) (C : Correction g)
+    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
+    (hq : letI := openAction P C ρ hρ ε
+      IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ))) :
+    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε) :=
+  letI := openCharts P ρ ε
+  letI := openAction P C ρ hρ ε
+  CoveringQuotient.chartedSpace (E := (Fin (g+1) → ℂ) × ℝ) hq
+
@@ -2000,5 +2024,7 @@ the parameter is the last coordinate. -/
-private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
-    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) :
-    letI := jointCharts P C hR
-    ∀ x : JointOpen P C ρ hR.le_radius ε,
-      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hR.le_radius ε) ((Fin (g+1) → ℂ) × ℝ),
+private theorem joint_product_charts_of_covering [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
+    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
+    (hq : letI := openAction P C ρ hρ ε
+      IsQuotientCoveringMap (openMk P C ρ hρ ε) (Multiplicative (Fin g → ℤ))) :
+    letI := jointChartsOfCovering P C ρ hρ ε hq
+    ∀ x : JointOpen P C ρ hρ ε,
+      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hρ ε) ((Fin (g+1) → ℂ) × ℝ),
@@ -2009,2 +2035,2 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-          (jointHeightParameter P C ρ hR.le_radius ε y.val).1.val=∏ i, (e y).1 i ∧
-          (jointHeightParameter P C ρ hR.le_radius ε y.val).2.val=(e y).2 := by
+          (jointHeightParameter P C ρ hρ ε y.val).1.val=∏ i, (e y).1 i ∧
+          (jointHeightParameter P C ρ hρ ε y.val).2.val=(e y).2 := by
@@ -2015,2 +2041,2 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-  let _ := openAction P C ρ hR.le_radius ε
-  let _ := jointAction P C ρ hR.le_radius ε
+  let _ := openAction P C ρ hρ ε
+  let _ := jointAction P C ρ hρ ε
@@ -2018,3 +2044,2 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-  have hG := open_smul_smooth P C ρ hR.le_radius ε
-  have hq := openMk_covering P C hR
-  let _ := jointCharts P C hR
+  have hG := open_smul_smooth P C ρ hρ ε
+  let _ := jointChartsOfCovering P C ρ hρ ε hq
@@ -2036 +2061 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-  have hσs : openMk P C ρ hR.le_radius ε w ∈ σ.source :=
+  have hσs : openMk P C ρ hρ ε w ∈ σ.source :=
@@ -2038 +2063 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-  have hσv : σ (openMk P C ρ hR.le_radius ε w) = w :=
+  have hσv : σ (openMk P C ρ hρ ε w) = w :=
@@ -2059 +2084 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-      (openMk P C ρ hR.le_radius ε) := CoveringQuotient.contMDiff_project hq ∞ hG
+      (openMk P C ρ hρ ε) := CoveringQuotient.contMDiff_project hq ∞ hG
@@ -2089 +2114 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-        JointOpen P C ρ hR.le_radius ε) = openMk P C ρ hR.le_radius ε :=
+        JointOpen P C ρ hρ ε) = openMk P C ρ hρ ε :=
@@ -2097 +2122 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
-    have hqy : openMk P C ρ hR.le_radius ε (σ y) = y :=
+    have hqy : openMk P C ρ hρ ε (σ y) = y :=
@@ -2109,0 +2135,75 @@ private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C :
+private theorem joint_product_charts [Countable ι] (P : PeriodicFan g ι) (C : Correction g)
+    {ρ ε : ℝ} (hR : RadiusBound P C ρ ε) :
+    letI := jointCharts P C hR
+    ∀ x : JointOpen P C ρ hR.le_radius ε,
+      ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hR.le_radius ε) ((Fin (g+1) → ℂ) × ℝ),
+        x ∈ e.source ∧
+        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
+        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
+        ∀ y ∈ e.source,
+          (jointHeightParameter P C ρ hR.le_radius ε y.val).1.val=∏ i, (e y).1 i ∧
+          (jointHeightParameter P C ρ hR.le_radius ε y.val).2.val=(e y).2 :=
+  joint_product_charts_of_covering P C ρ hR.le_radius ε (openMk_covering P C hR)
+
+/-- The projection from the height tube times the open parameter interval to its quotient. -/
+def jointProjection {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
+    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
+    (w : ToricTube P.fan P.heightOne ρ ×
+      (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
+    JointOpen P C ρ hρ ε := openMk P C ρ hρ ε w
+
+/-- The smooth quotient structure induced by the product of the tube and the parameter interval,
+with local product coordinates for the height and the parameter. -/
+theorem FillingData.coherent_joint {g : ℕ} {ι : Type u} [Countable ι]
+    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
+    (A : FillingData P C ρ hρ ε) :
+    ∃ J : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε),
+      letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
+      letI : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
+          (ToricTube P.fan P.heightOne ρ ×
+            (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :=
+        prodChartedSpace _ _ _ _
+      letI := J
+      IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε) ∧
+      IsLocalDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
+        (jointProjection P C ρ hρ ε) ∧
+      ∀ x : JointOpen P C ρ hρ ε,
+        ∃ e : OpenPartialHomeomorph (JointOpen P C ρ hρ ε) ((Fin (g+1) → ℂ) × ℝ),
+          x ∈ e.source ∧
+          ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
+          ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
+          ∀ y ∈ e.source,
+            (jointHeightParameter P C ρ hρ ε y.val).1.val=∏ i, (e y).1 i ∧
+            (jointHeightParameter P C ρ hρ ε y.val).2.val=(e y).2 := by
+  let _ := openCharts P ρ ε
+  let _ := openAction P C ρ hρ ε
+  have hq := openMk_covering_of_action P C ρ hρ ε A.free A.proper_action
+  let J := jointChartsOfCovering P C ρ hρ ε hq
+  let _ := J
+  have := open_isManifold P ρ ε
+  have hG := open_smul_smooth P C ρ hρ ε
+  have hsm := CoveringQuotient.isManifold hq ∞ hG
+  refine ⟨J, hsm, ?_, joint_product_charts_of_covering P C ρ hρ ε hq⟩
+  intro w
+  let σ := CoveringQuotient.localInverse hq w
+  have hσ : ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
+      σ σ.source :=
+    CoveringQuotient.contMDiffOn_of_comp hq _ ∞ σ.open_source
+      (CoveringQuotient.contMDiffOn_lift hq ∞ hG w)
+  let e : PartialDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ)
+      (ToricTube P.fan P.heightOne ρ × openInterval ε) (JointOpen P C ρ hρ ε) ∞ :=
+    { toPartialEquiv := σ.symm.toPartialEquiv
+      open_source := σ.open_target
+      open_target := σ.open_source
+      contMDiffOn_toFun := by
+        change ContMDiffOn _ _ ∞ σ.symm σ.target
+        have heq : (σ.symm : ToricTube P.fan P.heightOne ρ × openInterval ε →
+            JointOpen P C ρ hρ ε) = openMk P C ρ hρ ε :=
+          CoveringQuotient.localInverse_symm hq w
+        rw [heq]
+        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
+      contMDiffOn_invFun := hσ }
+  refine ⟨e, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
+  intro y _
+  exact (congrFun (CoveringQuotient.localInverse_symm hq w) y).symm
+
diff --git a/Lib/Geometry/Complex/Cusp/Uniformization.lean b/Lib/Geometry/Complex/Cusp/Uniformization.lean
index 5e44a67e..3db46d76 100644
--- a/Lib/Geometry/Complex/Cusp/Uniformization.lean
+++ b/Lib/Geometry/Complex/Cusp/Uniformization.lean
@@ -287,0 +288,36 @@ private theorem denseInverse_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) :
+/-- Dense torus coordinates are local holomorphic coordinates on the positive-height tube. -/
+theorem denseTorusPoint_localBiholomorphic {g : ℕ} {ι : Type u}
+    (P : PeriodicFan g ι) (ρ : ℝ) :
+    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
+    IsLocalDiffeomorph 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (denseTorusPoint P ρ) := by
+  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
+  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
+  let f : ToricOpen g ρ → torusPart P ρ := fun t =>
+    ⟨denseTorusPoint P ρ t, by
+      change toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val ≠ 0
+      rw [toricHeight_dense]
+      exact norm_pos_iff.mp t.property.2.1⟩
+  have hf : ContMDiff 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 f :=
+    (ComplexManifold.holomorphic_into_open_iff (torusPart P ρ) f).mpr (dense_holomorphic P ρ)
+  let e : ToricOpen g ρ ≃ₜ torusPart P ρ :=
+    { toFun := f
+      invFun := denseInverse P ρ
+      left_inv t := dense_injective P ρ (dense_denseInverse P ρ (f t))
+      right_inv t := Subtype.ext (dense_denseInverse P ρ t)
+      continuous_toFun := hf.continuous
+      continuous_invFun := (denseInverse_holomorphic P ρ).continuous }
+  intro t
+  let _ : Nonempty (ToricOpen g ρ) := ⟨t⟩
+  let ep := e.toOpenPartialHomeomorph
+  let ed : PartialDiffeomorph 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ)
+      (ToricOpen g ρ) (torusPart P ρ) 1 :=
+    { toPartialEquiv := ep.toPartialEquiv
+      open_source := ep.open_source
+      open_target := ep.open_target
+      contMDiffOn_toFun := hf.contMDiffOn
+      contMDiffOn_invFun := (denseInverse_holomorphic P ρ).contMDiffOn }
+  have he : IsLocalDiffeomorphAt 𝓘(ℂ,(Fin g → ℂ) × ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 e t :=
+    ⟨ed, by trivial, fun _ _ => rfl⟩
+  exact he.comp 𝓘(ℂ,Fin (g+1) → ℂ) (ToricTube P.fan P.heightOne ρ)
+    (ComplexManifold.open_inclusion (torusPart P ρ) (e t))
+
```

## RelativeWorking.lean

SHA-256: `9db415b7c05d9746cb26b29a964b8848e07e7eb28d7a389cff3443b1fc83d1b0`.

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Flow.NormalCrossingDeformation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homeomorph.Quotient

noncomputable section
open Set Function Filter Topology Manifold Asymptotics
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling
universe u v w

def CrossingAt {d : ℕ} {X : Type v} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (h : X → ℂ) (x : X) (k : ℕ) : Prop :=
  0 < k ∧ k ≤ d ∧ ∃ φ : OpenPartialHomeomorph X (Fin d → ℂ), x ∈ φ.source ∧
    HolOn A.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
    HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) A.charts φ.symm φ.target ∧
    (∀ i : Fin d, i.val < k → φ x i=0) ∧
    ∀ y ∈ φ.source, h y=∏ i : Fin d with i.val < k, φ y i
def realPeriodPoint {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (a : ℝ)
    (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (n m : Fin g → ℝ) : Filled P (scaledCorrection C a) ρ hρ :=
  filledMk P (scaledCorrection C a) ρ hρ
    (denseTorusPoint P ρ ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
      ((n j:ℂ)+(periodMatrix P.block C a ζ).mulVec (fun i => (m i:ℂ)) j))),
      Complex.exp (2*Real.pi*Complex.I*ζ)),by
      exact ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩⟩)

private theorem pow_order_le {k l : ℕ}
    (h : (fun z : ℂ => z^k) =O[𝓝 0] (fun z : ℂ => z^l)) : l ≤ k := by
  by_contra! hlt
  have hn : ∃ᶠ z in 𝓝 (0:ℂ), z^k ≠ 0 :=
    by
    have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z^k ≠ 0 :=
      Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => pow_ne_zero k hz)
    exact Filter.Frequently.filter_mono he.frequently nhdsWithin_le_nhds
  exact h.not_isLittleO hn (isLittleO_pow_pow hlt)

private theorem product_order_le {d k l : ℕ} (hl : l ≤ d) (f : ℂ → Fin d → ℂ)
    (hf : DifferentiableAt ℝ f 0) (h0 : ∀ i : Fin d, i.val < l → f 0 i = 0)
    (heq : ∀ᶠ z in 𝓝 (0:ℂ), z^k = ∏ i : Fin d with i.val < l, f z i) : l ≤ k := by
  have hcoord (i : Fin d) (hi : i ∈ Finset.univ.filter (fun i : Fin d => i.val < l)) :
      (fun z => f z i) =O[𝓝 (0:ℂ)] (fun z : ℂ => z) := by
    have hi' := (Finset.mem_filter.mp hi).2
    simpa only [h0 i hi', sub_zero] using ((differentiableAt_pi.mp hf i).isBigO_sub)
  have hp := IsBigO.finsetProd hcoord
  have hc : (Finset.univ.filter (fun i : Fin d => i.val < l)).card = l := by
    rw [Fin.card_filter_val_lt, min_eq_right hl]
  have hp' : (fun z => ∏ i : Fin d with i.val < l, f z i) =O[𝓝 (0:ℂ)]
      (fun z : ℂ => z^l) := by
    simpa only [Finset.prod_const, hc] using hp
  exact pow_order_le (hp'.congr' (Filter.EventuallyEq.symm heq) Filter.EventuallyEq.rfl)

private theorem crossing_le_of_smooth {d e k l : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin e → ℂ) Y)
    (h : X → ℂ) (h' : Y → ℂ) (f : X → Y)
    (hf : Smooth A.charts B.charts f) (hh : ∀ x, h' (f x) = h x)
    (x : X) (hx : CrossingAt A h x k) (hy : CrossingAt B h' (f x) l) : l ≤ k := by
  let _ := A.charts
  let _ := B.charts
  have := A.manifold
  have := B.manifold
  obtain ⟨_, hk, φ, hxφ, _, hφi, hφz, hφh⟩ := hx
  obtain ⟨_, hl, ψ, hyψ, hψ, _, hψz, hψh⟩ := hy
  have hφi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφi
  have hψ' : ContMDiffOn 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) 1 ψ ψ.source := hψ
  have hφr := ComplexManifold.contMDiffAt_real_of_holomorphic
    (hφi'.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hxφ)))
  have hψr := ComplexManifold.contMDiffAt_real_of_holomorphic
    (hψ'.contMDiffAt (ψ.open_source.mem_nhds hyψ))
  let line : ℂ → Fin d → ℂ := fun z => φ x + fun _ => z
  have hline0 : line 0 = φ x := by ext i; simp [line]
  have hline : ContDiff ℝ ∞ line :=
    contDiff_const.add (contDiff_pi.mpr fun _ => contDiff_id)
  let path : ℂ → X := fun z => φ.symm (line z)
  have hpath0 : path 0 = x := by
    dsimp only [path]
    rw [hline0, φ.left_inv hxφ]
  have hpath : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ path 0 := by
    apply ContMDiffAt.comp 0 _ hline.contMDiff.contMDiffAt
    rw [hline0]
    convert! hφr using 1
  have hfs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ f := hf
  let q : ℂ → Fin e → ℂ := fun z => ψ (f (path z))
  have hq : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin e → ℂ) ∞ q 0 := by
    apply ContMDiffAt.comp 0 _ ((hfs (path 0)).comp 0 hpath)
    simp only [Function.comp_apply, hpath0]
    convert! hψr using 1
  apply product_order_le hl q ((contMDiffAt_iff_contDiffAt.mp hq).differentiableAt (by simp))
  · intro i hi
    simpa only [q, hpath0] using hψz i hi
  · have hLt : ∀ᶠ z in 𝓝 (0:ℂ), line z ∈ φ.target := by
      apply hline.continuous.continuousAt
      rw [hline0]
      exact φ.open_target.mem_nhds (φ.map_source hxφ)
    have hPt : ∀ᶠ z in 𝓝 (0:ℂ), f (path z) ∈ ψ.source := by
      apply (hfs.continuous.continuousAt.comp hpath.continuousAt)
      simp only [Function.comp_apply, hpath0]
      exact ψ.open_source.mem_nhds hyψ
    filter_upwards [hLt, hPt] with z hz hz'
    have hprod : h (path z) = z^k := by
      rw [hφh (path z) (φ.map_target hz)]
      have hcoord : φ (path z) = line z := φ.right_inv hz
      rw [hcoord]
      calc
        (∏ i : Fin d with i.val < k, line z i) =
            ∏ i : Fin d with i.val < k, z := by
          apply Finset.prod_congr rfl
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [line, Pi.add_apply, hφz i hi, zero_add]
        _ = z^k := by rw [Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hk]
    exact hprod.symm.trans ((hh (path z)).symm.trans (hψh (f (path z)) hz'))

private theorem CrossingAt.height_zero {d k : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Atlas (Fin d → ℂ) X} {h : X → ℂ} {x : X} (hx : CrossingAt A h x k) : h x = 0 := by
  obtain ⟨hk, hkd, φ, hxφ, _, _, hz, hh⟩ := hx
  rw [hh x hxφ]
  let i : Fin d := ⟨0, lt_of_lt_of_le hk hkd⟩
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩) (hz i hk)

private theorem crossing_preserved {d e k : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin e → ℂ) Y)
    (h : X → ℂ) (h' : Y → ℂ) (D : X ≃ₜ Y)
    (hD : Smooth A.charts B.charts D) (hDi : Smooth B.charts A.charts D.symm)
    (hh : ∀ x, h' (D x) = h x)
    (hB : ∀ y, h' y = 0 → ∃ j, CrossingAt B h' y j)
    (x : X) (hx : CrossingAt A h x k) : CrossingAt B h' (D x) k := by
  obtain ⟨j, hj⟩ := hB (D x) ((hh x).trans hx.height_zero)
  have h1 : j ≤ k := crossing_le_of_smooth A B h h' D hD hh x hx hj
  have hhi : ∀ y, h (D.symm y) = h' y := fun y => by
    rw [← hh (D.symm y), D.apply_symm_apply]
  have h2 : k ≤ j := by
    have hx' : CrossingAt A h (D.symm (D x)) k := by simpa only [D.symm_apply_apply] using hx
    exact crossing_le_of_smooth B A h' h D.symm hDi hhi (D x) hj hx'
  exact (le_antisymm h1 h2) ▸ hj

private theorem isOpenQuotientMap_fibre {X : Type u} {B : Type v} {Q : Type w}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Q]
    (S : Set B) (q : X × S → Q) (hq : IsOpenQuotientMap q)
    (p : Q → B) (hp : ∀ z, p (q z) = z.2.val) (a : S) :
    IsOpenQuotientMap (fun x : X => (⟨q (x,a), hp (x,a)⟩ : {y : Q // p y = a.val})) := by
  let e : X ≃ₜ {z : X × S // p (q z) = a.val} :=
    { toFun x := ⟨(x,a), hp (x,a)⟩
      invFun z := z.val.1
      left_inv _ := rfl
      right_inv z := by
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext ((hp z.val).symm.trans z.property).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  exact (hq.restrictPreimage {y : Q | p y = a.val}).comp e.isOpenQuotientMap

private theorem jointProjection_surjective {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) :
    Function.Surjective (jointProjection P C ρ hρ ε) := by
  rintro ⟨y, hy⟩
  obtain ⟨⟨x,a⟩, rfl⟩ := Quotient.mk_surjective y
  exact ⟨(x, ⟨a.val, hy⟩), rfl⟩

private def fibreHomeomorph {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (hq : IsOpenQuotientMap (jointProjection P C ρ hρ ε))
    (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    Filled P (scaledCorrection C a) ρ hρ ≃ₜ
      {x : JointOpen P C ρ hρ ε // (jointHeightParameter P C ρ hρ ε x.val).2.val = a} := by
  let p : JointOpen P C ρ hρ ε → ℝ := fun x => (jointHeightParameter P C ρ hρ ε x.val).2.val
  let ap : Set.Ioo (-ε) (1+ε) := ⟨a,ha⟩
  let j : ToricTube P.fan P.heightOne ρ → {x : JointOpen P C ρ hρ ε // p x = a} :=
    fun x => ⟨jointProjection P C ρ hρ ε (x,ap), rfl⟩
  have hj : IsOpenQuotientMap j :=
    isOpenQuotientMap_fibre (Set.Ioo (-ε) (1+ε)) (jointProjection P C ρ hρ ε) hq p
      (fun _ => rfl) ap
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  let _ := jointAction P C ρ hρ ε
  have heq : ∀ x y, MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ) x y ↔ j x = j y := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Quotient.sound ⟨m, Prod.ext hm rfl⟩
    · intro h
      have h' := congrArg (fun z => z.val.val) h
      obtain ⟨m, hm⟩ := Quotient.exact h'
      exact ⟨m, congrArg Prod.fst hm⟩
  exact (Homeomorph.Quotient.congrRight heq).trans (Topology.IsQuotientMap.homeomorph (f := ⟨j, hj.continuous⟩) hj.isQuotientMap)

private def familyOfCharts {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace ((Fin n → ℂ) × ℝ) M] (p : M → ℝ) (h : M → ℂ)
    (hc : ∀ x : M,
      ∃ e : OpenPartialHomeomorph M ((Fin n → ℂ) × ℝ), x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source, h y = ∏ i, (e y).1 i ∧ p y = (e y).2) :
    NormalCrossingDeformation.Family n M := by
  choose e he hs hsi hcoord using hc
  let c : M → PartialDiffeomorph 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ)
      M ((Fin n → ℂ) × ℝ) ∞ := fun x =>
    { toPartialEquiv := (e x).toPartialEquiv
      open_source := (e x).open_source
      open_target := (e x).open_target
      contMDiffOn_toFun := hs x
      contMDiffOn_invFun := hsi x }
  have hcs (x : M) : ContMDiffAt 𝓘(ℝ, (Fin n → ℂ) × ℝ) 𝓘(ℝ, (Fin n → ℂ) × ℝ) ∞ (c x) x :=
    (c x).contMDiffOn.contMDiffAt ((c x).open_source.mem_nhds (he x))
  refine
    { parameter := p
      height := h
      charts := c
      centered := he
      coordinates := fun _ => Finset.univ
      parameter_chart := fun x y hy => (hcoord x y hy).2
      height_chart := fun x y hy => by simpa [c] using (hcoord x y hy).1
      parameter_smooth := ?_
      height_smooth := ?_ }
  · intro x
    have hp := (contDiff_snd.contMDiff.contMDiffAt).comp x (hcs x)
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (he x)] with y hy
    exact (hcoord x y hy).2
  · have hP : ContDiff ℝ ∞ (fun w : (Fin n → ℂ) × ℝ => ∏ i, w.1 i) := by
      exact contDiff_prod fun i _ => (contDiff_apply ℝ ℂ i).comp contDiff_fst
    intro x
    have hp := hP.contMDiff.contMDiffAt.comp x (hcs x)
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (he x)] with y hy
    exact (hcoord x y hy).1

open NormalCrossingDeformation
private theorem contMDiffAt_fibre_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (D : Family n M) (a : ℝ) {f : X → Fibre D a} {x : X} :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Fin n → ℂ) ∞ f x ↔
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ (fun y => (f y).val) x := by
  have := fibre_manifold D a
  constructor
  · intro hf
    let z := f x
    have hz : z ∈ (NormalCrossingDeformation.fibreChart D a z).source := D.centered z.val
    have hc : ContMDiffAt 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Fin n → ℂ) ∞ (NormalCrossingDeformation.fibreChart D a z) z :=
      (contMDiffOn_chart (x := z)).contMDiffAt ((NormalCrossingDeformation.fibreChart D a z).open_source.mem_nhds hz)
    have hpair : ContMDiff 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Model n) ∞
        (fun w : Fin n → ℂ => ((w,a) : Model n)) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
    have hcoord := hpair.contMDiffAt.comp x (hc.comp x hf)
    have ht : ((NormalCrossingDeformation.fibreChart D a z z), a) ∈ (D.charts z.val).target :=
      (NormalCrossingDeformation.fibreChart D a z).map_source hz
    have hi := (D.charts z.val).symm.contMDiffOn.contMDiffAt
      ((D.charts z.val).open_target.mem_nhds ht)
    have hs := hi.comp x hcoord
    refine hs.congr_of_eventuallyEq ?_
    have hev := hf.continuousAt ((NormalCrossingDeformation.fibreChart D a z).open_source.mem_nhds hz)
    filter_upwards [hev] with y hy
    change (f y).val = (D.charts z.val).symm ((D.charts z.val (f y).val).1, a)
    have he : ((D.charts z.val (f y).val).1,a) = D.charts z.val (f y).val :=
      Prod.ext rfl ((D.parameter_chart z.val (f y).val hy).symm.trans (f y).property).symm
    rw [he]
    exact ((D.charts z.val).left_inv hy).symm
  · intro hf
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hf.continuousAt, ?_⟩
    have hs : (D.charts (f x).val).source ∈ 𝓝 ((f x).val) :=
      (D.charts (f x).val).open_source.mem_nhds (D.centered _)
    have hfst : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,Fin n → ℂ) ∞ (Prod.fst : Model n → Fin n → ℂ) :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    exact hfst.contMDiffAt.comp x (((D.charts (f x).val).contMDiffOn.contMDiffAt hs).comp x hf)

@[instance_reducible]
private def canonicalJointCharts {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose

private def canonicalFamily {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    NormalCrossingDeformation.Family (g+1) (JointOpen P C ρ hρ ε) :=
  letI := canonicalJointCharts P C ρ hρ ε A
  familyOfCharts (fun x => (jointHeightParameter P C ρ hρ ε x.val).2.val)
    (fun x => (jointHeightParameter P C ρ hρ ε x.val).1.val)
    (A.coherent_joint P C ρ hρ ε).choose_spec.2.2

private theorem canonicalFamily_manifold {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose_spec.1

private theorem canonicalProjection_local {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) :
    letI := (toricTubeAtlas P.fan P.heightOne ρ).charts
    letI : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
        (ToricTube P.fan P.heightOne ρ ×
          (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) := prodChartedSpace _ _ _ _
    letI := canonicalJointCharts P C ρ hρ ε A
    IsLocalDiffeomorph 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
      (jointProjection P C ρ hρ ε) :=
  (A.coherent_joint P C ρ hρ ε).choose_spec.2.1

private theorem canonicalProjection_open {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) : IsOpenQuotientMap (jointProjection P C ρ hρ ε) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ)
      (ToricTube P.fan P.heightOne ρ ×
        (⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) := prodChartedSpace _ _ _ _
  let _ := canonicalJointCharts P C ρ hρ ε A
  have hq := canonicalProjection_local P C ρ hρ ε A
  exact ⟨jointProjection_surjective P C ρ hρ ε, hq.contMDiff.continuous, hq.isLocalHomeomorph.isOpenMap⟩

private def filledFibreHomeomorph {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    letI := canonicalJointCharts P C ρ hρ ε A
    Filled P (scaledCorrection C a) ρ hρ ≃ₜ
      NormalCrossingDeformation.Fibre (canonicalFamily P C ρ hρ ε A) a :=
  fibreHomeomorph P C ρ hρ ε (canonicalProjection_open P C ρ hρ ε A) a ha

private theorem filledFibreHomeomorph_mk {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε))
    (x : ToricTube P.fan P.heightOne ρ) :
    (filledFibreHomeomorph P C ρ hρ ε A a ha (filledMk P (scaledCorrection C a) ρ hρ x)).val =
      jointProjection P C ρ hρ ε (x, ⟨a, ha⟩) := rfl

private theorem filledFibreHomeomorph_smooth {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε)) :
    letI := canonicalJointCharts P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    let e := filledFibreHomeomorph P C ρ hρ ε A a ha
    Smooth (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts (fibreChartedSpace D a) e ∧
    Smooth (fibreChartedSpace D a) (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts e.symm := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let D := canonicalFamily P C ρ hρ ε A
  let e := filledFibreHomeomorph P C ρ hρ ε A a ha
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-ε) (1+ε), isOpen_Ioo⟩
  let ap : U := ⟨a,ha⟩
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have := (toricTubeAtlas P.fan P.heightOne ρ).manifold
  have : IsManifold 𝓘(ℝ,Fin (g+1) → ℂ) ∞ (ToricTube P.fan P.heightOne ρ) :=
    ComplexManifold.induced_real_isManifold
  let _ : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (ToricTube P.fan P.heightOne ρ × U) :=
    prodChartedSpace _ _ _ _
  let _ := (A.atlas a (Set.Ioo_subset_Icc_self ha)).charts
  have := (A.atlas a (Set.Ioo_subset_Icc_self ha)).manifold
  have : IsManifold 𝓘(ℝ,Fin (g+1) → ℂ) ∞ (Filled P (scaledCorrection C a) ρ hρ) :=
    ComplexManifold.induced_real_isManifold
  have := canonicalFamily_manifold P C ρ hρ ε A
  have := A.joint_hausdorff
  have := A.joint_countable
  have := fibre_manifold D a
  have hq := canonicalProjection_local P C ρ hρ ε A
  have hqf := A.quotient_local a (Set.Ioo_subset_Icc_self ha)
  have hqfr : ContMDiff 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,Fin (g+1) → ℂ) ∞
      (filledMk P (scaledCorrection C a) ρ hρ) := fun x =>
    ComplexManifold.contMDiffAt_real_of_holomorphic (hqf.contMDiff x)
  constructor
  · intro z
    apply (contMDiffAt_fibre_iff D a).mpr
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    let L := (hqf x).localInverse
    have hL := ComplexManifold.contMDiffAt_real_of_holomorphic (hqf x).localInverse_contMDiffAt
    have hp : ContMDiffAt 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞
        (fun y => ((L y, ap) : ToricTube P.fan P.heightOne ρ × U))
        (filledMk P (scaledCorrection C a) ρ hρ x) := by
      rw [modelWithCornersSelf_prod]
      exact hL.prodMk contMDiffAt_const
    have hcomp := hq.contMDiff.contMDiffAt.comp _ hp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(hqf x).localInverse_eventuallyEq_right] with y hy
    change (e y).val = jointProjection P C ρ hρ ε (L y, ap)
    calc
      (e y).val = (e (filledMk P (scaledCorrection C a) ρ hρ (L y))).val :=
        congrArg (fun v => (e v).val) hy.symm
      _ = _ := filledFibreHomeomorph_mk P C ρ hρ ε A a ha (L y)
  · intro z
    obtain ⟨x, hx⟩ := Quotient.mk_surjective (e.symm z)
    change filledMk P (scaledCorrection C a) ρ hρ x = e.symm z at hx
    have hz : jointProjection P C ρ hρ ε (x,ap) = z.val := by
      rw [← filledFibreHomeomorph_mk P C ρ hρ ε A a ha x]
      change (e (filledMk P (scaledCorrection C a) ρ hρ x)).val = z.val
      rw [hx, e.apply_symm_apply]
    let L := (hq (x,ap)).localInverse
    have hL : ContMDiffAt 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞ L z.val := by
      rw [← hz]
      exact (hq (x,ap)).localInverse_contMDiffAt
    have hv : ContMDiffAt 𝓘(ℝ,Fin (g+1) → ℂ) 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) ∞
        (Subtype.val : Fibre D a → JointOpen P C ρ hρ ε) z :=
      (contMDiffAt_fibre_iff D a).mp contMDiffAt_id
    have hfst : ContMDiff 𝓘(ℝ,(Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ,Fin (g+1) → ℂ) ∞
        (Prod.fst : ToricTube P.fan P.heightOne ρ × U → ToricTube P.fan P.heightOne ρ) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hcomp := hqfr.contMDiffAt.comp z (hfst.contMDiffAt.comp z (hL.comp z hv))
    refine hcomp.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 z.val, jointProjection P C ρ hρ ε (L y) = y := by
      rw [← hz]
      exact (hq (x,ap)).localInverse_eventuallyEq_right
    filter_upwards [hv.continuousAt hev] with y hy
    change e.symm y = filledMk P (scaledCorrection C a) ρ hρ (L y.val).1
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [filledFibreHomeomorph_mk P C ρ hρ ε A a ha]
    have hp : (L y.val).2.val = a := by
      have ht := congrArg (fun v => (jointHeightParameter P C ρ hρ ε v.val).2.val) hy
      exact ht.trans y.property
    have hpa : (L y.val).2 = ap := Subtype.ext hp
    exact hy.symm.trans (congrArg (jointProjection P C ρ hρ ε) (Prod.ext rfl hpa))

private theorem canonicalFamily_compact {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (hε : 0 < ε) (A : FillingData P C ρ hρ ε)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ Metric.ball 0 ρ) :
    letI := canonicalJointCharts P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    IsCompact {x : JointOpen P C ρ hρ ε | D.parameter x ∈ Set.Icc 0 1 ∧ D.height x ∈ K} := by
  have hball : IsCompact (Subtype.val ⁻¹' K : Set (Metric.ball (0:ℂ) ρ)) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' (Subtype.val ⁻¹' K : Set (Metric.ball (0:ℂ) ρ)) = K := by
      ext q
      constructor
      · rintro ⟨y,hy,rfl⟩; exact hy
      · intro hq; exact ⟨⟨q,hKρ hq⟩,hq,rfl⟩
    rwa [he]
  let L : Set (Set.Icc (-ε) (1+ε)) := {a | a.val ∈ Set.Icc (0:ℝ) 1}
  have hL : IsCompact L := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have hp := A.joint_proper.isCompact_preimage (hball.prod hL)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val ''
      {x : JointOpen P C ρ hρ ε |
        (jointHeightParameter P C ρ hρ ε x.val).2.val ∈ Set.Icc 0 1 ∧
        (jointHeightParameter P C ρ hρ ε x.val).1.val ∈ K} =
      jointHeightParameter P C ρ hρ ε ⁻¹' ((Subtype.val ⁻¹' K) ×ˢ L) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.2,hy.1⟩
    · intro hx
      have ha : (jointHeightParameter P C ρ hρ ε x).2.val ∈ Set.Ioo (-ε) (1+ε) :=
        ⟨lt_of_lt_of_le (by linarith) hx.2.1, lt_of_le_of_lt hx.2.2 (by linarith)⟩
      exact ⟨⟨x,ha⟩,⟨hx.2,hx.1⟩,rfl⟩
  change IsCompact (Subtype.val '' {x : JointOpen P C ρ hρ ε |
    (jointHeightParameter P C ρ hρ ε x.val).2.val ∈ Set.Icc 0 1 ∧
    (jointHeightParameter P C ρ hρ ε x.val).1.val ∈ K})
  rw [he]
  exact hp

private theorem filledFibreHomeomorph_height {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Ioo (-ε) (1+ε))
    (x : Filled P (scaledCorrection C a) ρ hρ) :
    letI := canonicalJointCharts P C ρ hρ ε A
    (canonicalFamily P C ρ hρ ε A).height (filledFibreHomeomorph P C ρ hρ ε A a ha x).val =
      (filledHeight P (scaledCorrection C a) ρ hρ x).val := by
  refine Quotient.inductionOn x fun y => ?_
  rfl

private theorem normalCrossings_exists_crossing {d : ℕ} {X : Type u} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (h : X → ℂ) (hA : NormalCrossings A h) :
    ∀ x, h x = 0 → ∃ k, CrossingAt A h x k := by
  intro x hx
  obtain ⟨φ,hxφ,k,hk,hkd,hφ,hφi,hz,hh⟩ := hA x hx
  exact ⟨k,hk,hkd,φ,hxφ,hφ,hφi,hz,hh⟩

private theorem endpoint_comparison {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (hε : 0 < ε) (A : FillingData P C ρ hρ ε) :
    letI := canonicalJointCharts P C ρ hρ ε A
    letI := canonicalFamily_manifold P C ρ hρ ε A
    let D := canonicalFamily P C ρ hρ ε A
    ∀ (V : (x : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ,Model (g+1)) x),
      ContMDiff 𝓘(ℝ,Model (g+1)) 𝓘(ℝ,Model (g+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,Model (g+1)) (JointOpen P C ρ hρ ε))) →
      (∀ x, mfderiv 𝓘(ℝ,Model (g+1)) 𝓘(ℝ) D.parameter x (V x) = 1) →
      (∀ x, mfderiv 𝓘(ℝ,Model (g+1)) 𝓘(ℝ,ℂ) D.height x (V x) = 0) →
      TangentToBranches D V →
      ∀ (W : (x : JointOpen P C ρ hρ ε) → TangentSpace 𝓘(ℝ,Model (g+1)) x) (B : Set ℂ),
      (∀ x, D.height x ∈ B → V x = W x) →
      ∃ F : Filled P (scaledCorrection C 0) ρ hρ ≃ₜ Filled P (scaledCorrection C 1) ρ hρ,
        Smooth (A.atlas 0 (by constructor <;> linarith)).charts
          (A.atlas 1 (by constructor <;> linarith)).charts F ∧
        Smooth (A.atlas 1 (by constructor <;> linarith)).charts
          (A.atlas 0 (by constructor <;> linarith)).charts F.symm ∧
        (∀ x, (filledHeight P (scaledCorrection C 1) ρ hρ (F x)).val =
          (filledHeight P (scaledCorrection C 0) ρ hρ x).val) ∧
        (∀ x k, CrossingAt (A.atlas 0 (by constructor <;> linarith))
            (fun y => (filledHeight P (scaledCorrection C 0) ρ hρ y).val) x k ↔
          CrossingAt (A.atlas 1 (by constructor <;> linarith))
            (fun y => (filledHeight P (scaledCorrection C 1) ρ hρ y).val) (F x) k) ∧
        ∀ x, ∃ γ : ℝ → JointOpen P C ρ hρ ε,
          γ 0 = (filledFibreHomeomorph P C ρ hρ ε A 0 (by constructor <;> linarith) x).val ∧
          γ 1 = (filledFibreHomeomorph P C ρ hρ ε A 1 (by constructor <;> linarith) (F x)).val ∧
          IsMIntegralCurveOn γ V (Set.Icc 0 1) ∧
          (D.height (γ 0) ∈ B → IsMIntegralCurveOn γ W (Set.Icc 0 1)) := by
  let _ := canonicalJointCharts P C ρ hρ ε A
  let _ := canonicalFamily_manifold P C ρ hρ ε A
  dsimp only
  let D := canonicalFamily P C ρ hρ ε A
  intro V hV hpV hhV htan W B hVW
  have := canonicalFamily_manifold P C ρ hρ ε A
  have := A.joint_hausdorff
  have := A.joint_countable
  have h0 : (0:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  have h1 : (1:ℝ) ∈ Set.Ioo (-ε) (1+ε) := by constructor <;> linarith
  have hI : Set.Icc (0:ℝ) 1 ⊆ Set.Ioo (-ε) (1+ε) := by
    intro t ht
    exact ⟨lt_of_lt_of_le h0.1 ht.1, lt_of_le_of_lt ht.2 h1.2⟩
  have hpar : Set.range D.parameter ⊆ Set.Ioo (-ε) (1+ε) := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hhρ : ∀ x, ‖D.height x‖ < ρ := fun x =>
    mem_ball_zero_iff.mp (jointHeightParameter P C ρ hρ ε x.val).1.property
  obtain ⟨G,hGh,hGγ⟩ := endpoint_transport D (Set.Ioo (-ε) (1+ε)) isOpen_Ioo hI hpar
    ρ A.positive hhρ (canonicalFamily_compact P C ρ hρ ε hε A)
    V hV hpV hhV htan W B hVW
  let e0 := filledFibreHomeomorph P C ρ hρ ε A 0 h0
  let e1 := filledFibreHomeomorph P C ρ hρ ε A 1 h1
  let F := (e0.trans G.toHomeomorph).trans e1.symm
  have he0 := filledFibreHomeomorph_smooth P C ρ hρ ε A 0 h0
  have he1 := filledFibreHomeomorph_smooth P C ρ hρ ε A 1 h1
  let _ := (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts
  let _ := (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts
  have hFs : Smooth (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts
      (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts F :=
    he1.2.comp (G.contMDiff.comp he0.1)
  have hFis : Smooth (A.atlas 1 (Set.Ioo_subset_Icc_self h1)).charts
      (A.atlas 0 (Set.Ioo_subset_Icc_self h0)).charts F.symm :=
    he0.2.comp (G.symm.contMDiff.comp he1.1)
  have hheight (x) : (filledHeight P (scaledCorrection C 1) ρ hρ (F x)).val =
      (filledHeight P (scaledCorrection C 0) ρ hρ x).val := by
    rw [← filledFibreHomeomorph_height P C ρ hρ ε A 1 h1]
    change D.height (e1 (e1.symm (G (e0 x)))).val = _
    rw [e1.apply_symm_apply, hGh]
    exact filledFibreHomeomorph_height P C ρ hρ ε A 0 h0 x
  refine ⟨F,hFs,hFis,hheight,?_,?_⟩
  · intro x k
    constructor
    · exact crossing_preserved _ _ _ _ F hFs hFis hheight
        (normalCrossings_exists_crossing _ _ (A.normal_crossings 1 (Set.Ioo_subset_Icc_self h1))) x
    · intro hx
      have hhi : ∀ y, (filledHeight P (scaledCorrection C 0) ρ hρ (F.symm y)).val =
          (filledHeight P (scaledCorrection C 1) ρ hρ y).val := fun y => by
        rw [← hheight (F.symm y), F.apply_symm_apply]
      have ht := crossing_preserved _ _ _ _ F.symm hFis hFs hhi
        (normalCrossings_exists_crossing _ _ (A.normal_crossings 0 (Set.Ioo_subset_Icc_self h0))) (F x) hx
      simpa only [F.symm_apply_apply] using ht
  · intro x
    obtain ⟨γ,hγ0,hγ1,hγ,_,hγW,_⟩ := hGγ (e0 x)
    refine ⟨γ,hγ0,?_,hγ,?_⟩
    · change γ 1 = (e1 (e1.symm (G (e0 x)))).val
      rw [e1.apply_symm_apply]
      exact hγ1
    · rw [hγ0]
      exact hγW

#print axioms endpoint_comparison



private theorem descend_field {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    (q : X → Y) (hq : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ q)
    (hsurj : Function.Surjective q)
    (V : (x : X) → TangentSpace 𝓘(ℝ,E) x)
    (hV : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) X)))
    (hinv : ∀ x x', q x = q x' →
      tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) q (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) X) =
      tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) q (⟨x',V x'⟩ : TangentBundle 𝓘(ℝ,E) X)) :
    ∃ W : (y : Y) → TangentSpace 𝓘(ℝ,F) y,
      ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F).tangent ∞
        (fun y => (⟨y,W y⟩ : TangentBundle 𝓘(ℝ,F) Y)) ∧
      ∀ x, tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) q (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) X) =
        (⟨q x,W (q x)⟩ : TangentBundle 𝓘(ℝ,F) Y) := by
  choose r hr using hsurj
  let W : (y : Y) → TangentSpace 𝓘(ℝ,F) y := fun y => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q (r y) (V (r y))
  let S : X → TangentBundle 𝓘(ℝ,F) Y := fun x =>
    tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) q (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) X)
  have hS : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F).tangent ∞ S :=
    (hq.contMDiff.contMDiff_tangentMap (by simp)).comp hV
  have he (y : Y) : (⟨y,W y⟩ : TangentBundle 𝓘(ℝ,F) Y) = S (r y) := by
    apply Bundle.TotalSpace.ext (hr y).symm
    rfl
  refine ⟨W,?_,?_⟩
  · intro y
    have hL : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (hq (r y)).localInverse y := by
      simpa only [hr y] using (hq (r y)).localInverse_contMDiffAt
    have hs := hS.contMDiffAt.comp y hL
    refine hs.congr_of_eventuallyEq ?_
    have hright : ∀ᶠ z in 𝓝 y, q ((hq (r y)).localInverse z) = z := by
      have ht := (hq (r y)).localInverse_eventuallyEq_right
      rw [hr y] at ht
      convert! ht using 1
    filter_upwards [hright] with z hz
    exact (he z).trans (hinv (r z) ((hq (r y)).localInverse z) ((hr z).trans hz.symm))
  · intro x
    exact (hinv x (r (q x)) (hr (q x)).symm).trans (he (q x)).symm

set_option pp.universes true
#check @jointProjection
#check @FillingData.coherent_joint
#check @denseTorusPoint_localBiholomorphic
#print axioms CrossingAt
#print axioms realPeriodPoint
#print axioms FillingData.coherent_joint
#print axioms denseTorusPoint_localBiholomorphic
#print axioms crossing_preserved
#print axioms filledFibreHomeomorph_smooth
#print axioms canonicalFamily_compact
#print axioms descend_field
end ComplexGeometry.CuspFilling
end
```

## RelativeWorking.out

SHA-256: `f0c4b42ed7596e6e6f997248401bd4f1aed48806946998314158a4a9565518fd`.

```text
'_private._stdin.0.ComplexGeometry.CuspFilling.endpoint_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@jointProjection.{u_1} : {g : ℕ} →
  {ι : Type u_1} →
    (P : PeriodicFan.{u_1} g ι) →
      (C : Correction g) →
        (ρ : ℝ) →
          (hρ : LE.le.{0} ρ C.radius) →
            (ε : ℝ) →
              Prod.{u_1, 0} (ToricTube.{u_1} (PeriodicFan.fan.{u_1} P) ⋯ ρ)
                  ↥(TopologicalSpace.Opens.mk.{0} (Ioo.{0} (Neg.neg.{0} ε) (HAdd.hAdd.{0, 0, 0} 1 ε)) ⋯) →
                JointOpen.{u_1} P C ρ hρ ε
@FillingData.coherent_joint.{u_1} : ∀ {g : ℕ} {ι : Type u_1} [Countable.{u_1 + 1} ι] (P : PeriodicFan.{u_1} g ι)
  (C : Correction g) (ρ : ℝ) (hρ : LE.le.{0} ρ C.radius) (ε : ℝ) (A : FillingData.{u_1} P C ρ hρ ε),
  ∃ J,
    IsManifold.{0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ)) ∞
        (JointOpen.{u_1} P C ρ hρ ε) ∧
      IsLocalDiffeomorph.{0, 0, 0, 0, 0, u_1, u_1}
          (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ))
          (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ)) ∞
          (jointProjection.{u_1} P C ρ hρ ε) ∧
        ∀ (x : JointOpen.{u_1} P C ρ hρ ε),
          ∃ e,
            Membership.mem.{u_1, u_1}
                (PartialEquiv.source.{u_1, 0}
                  (PartialHomeomorph.toPartialEquiv.{u_1, 0} (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} e)))
                x ∧
              ContMDiffOn.{0, 0, 0, u_1, 0, 0, 0}
                  (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ))
                  (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ)) ∞ (↑e)
                  (PartialEquiv.source.{u_1, 0}
                    (PartialHomeomorph.toPartialEquiv.{u_1, 0}
                      (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} e))) ∧
                ContMDiffOn.{0, 0, 0, 0, 0, 0, u_1}
                    (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ))
                    (modelWithCornersSelf.{0, 0} ℝ (Prod.{0, 0} (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ) ℝ)) ∞
                    (↑(OpenPartialHomeomorph.symm.{u_1, 0} e))
                    (PartialEquiv.target.{u_1, 0}
                      (PartialHomeomorph.toPartialEquiv.{u_1, 0}
                        (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} e))) ∧
                  ∀ (y : JointOpen.{u_1} P C ρ hρ ε),
                    Membership.mem.{u_1, u_1}
                        (PartialEquiv.source.{u_1, 0}
                          (PartialHomeomorph.toPartialEquiv.{u_1, 0}
                            (OpenPartialHomeomorph.toPartialHomeomorph.{u_1, 0} e)))
                        y →
                      Eq.{1} (↑(jointHeightParameter.{u_1} P C ρ hρ ε ↑y).1) (∏ i, (↑e y).1 i) ∧
                        Eq.{1} (↑(jointHeightParameter.{u_1} P C ρ hρ ε ↑y).2) (↑e y).2
@denseTorusPoint_localBiholomorphic.{u_1} : ∀ {g : ℕ} {ι : Type u_1} (P : PeriodicFan.{u_1} g ι) (ρ : ℝ),
  IsLocalDiffeomorph.{0, 0, 0, 0, 0, 0, u_1} (modelWithCornersSelf.{0, 0} ℂ (Prod.{0, 0} (Fin g → ℂ) ℂ))
    (modelWithCornersSelf.{0, 0} ℂ (Fin (HAdd.hAdd.{0, 0, 0} g 1) → ℂ)) 1 (denseTorusPoint.{u_1} P ρ)
'ComplexGeometry.CuspFilling.CrossingAt' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'ComplexGeometry.CuspFilling.realPeriodPoint' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'ComplexGeometry.CuspFilling.FillingData.coherent_joint' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'ComplexGeometry.CuspFilling.denseTorusPoint_localBiholomorphic' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'_private._stdin.0.ComplexGeometry.CuspFilling.crossing_preserved' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'_private._stdin.0.ComplexGeometry.CuspFilling.filledFibreHomeomorph_smooth' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'_private._stdin.0.ComplexGeometry.CuspFilling.canonicalFamily_compact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'_private._stdin.0.ComplexGeometry.CuspFilling.descend_field' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
```

## AnnularField.lean

SHA-256: `6e7326e939637317f91e42c7da2dd4969e3b04cde605d9ce71e7b8808dba2b77`.

```lean
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Flow.NormalCrossingDeformation

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace ComplexGeometry.CuspFilling
universe u v

private theorem matrix_inverse_smooth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) :
    ContDiffAt ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹) A := by
  have hd : ContDiff ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B.det) := by
    simp only [Matrix.det_apply]
    fun_prop
  have ha : ContDiff ℝ ∞ (fun B : Matrix (Fin n) (Fin n) ℝ => B.adjugate) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    apply ContDiff.sum
    intro σ hσ
    apply ContDiff.const_smul
    apply contDiff_prod
    intro k hk
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiff_const
    · fun_prop
  have hh := (hd.contDiffAt.inv hA.ne_zero).smul ha.contDiffAt
  convert! hh using 1
  ext B i j
  simp [Matrix.inv_def]

private def varyingDrift {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ℂ × ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  -Real.log ‖p.1‖ • B.map (Int.cast : ℤ → ℝ) +
    (2*Real.pi*p.2) • (C.value p.1).map Complex.im

private theorem varyingDrift_eq {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
    (A : FillingData P C ρ hρ ε) (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) (q : ℂ) :
    varyingDrift P.block C (q,a) = cuspDrift (restrictedPeriods P C ρ hρ ε A a ha) q := by
  ext i j
  simp [varyingDrift, cuspDrift, restrictedPeriods, Matrix.map_apply,
    Matrix.smul_apply, Matrix.add_apply, Complex.mul_im]
  ring

private theorem varyingDrift_smooth {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ℂ × ℝ) (hp : p.1 ≠ 0) (hq : ‖p.1‖ < C.radius) :
    ContDiffAt ℝ ∞ (varyingDrift B C) p := by
  have hc : ∀ i j, ContDiffAt ℝ ∞ (fun z : ℂ => C.value z i j) p.1 := by
    intro i j
    exact (C.holomorphic i j _ (mem_ball_zero_iff.mpr hq)).contDiffAt.restrict_scalars ℝ
  have hl : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.log ‖p.1‖) p :=
    (contDiffAt_fst.norm ℂ hp).log (norm_ne_zero_iff.mpr hp)
  unfold varyingDrift
  refine (hl.neg.smul contDiffAt_const).add ?_
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (2*Real.pi*p.2)*(C.value p.1 i j).im) p
  apply ContDiffAt.mul
  · fun_prop
  · exact Complex.imCLM.contDiff.contDiffAt.comp p ((hc i j).comp p contDiffAt_fst)

private def annularCoordinate {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ((Fin g → ℂ) × ℂ) × ℝ) : Fin g → ℝ :=
  (varyingDrift B C (p.1.2,p.2))⁻¹.mulVec (fun j => Real.log ‖p.1.1 j‖)

private theorem annularCoordinate_smooth {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε)
    (p : ((Fin g → ℂ) × ℂ) × ℝ)
    (hu : ∀ j, p.1.1 j ≠ 0) (hq : 0 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ)
    (ha : p.2 ∈ Set.Icc (-ε) (1+ε)) :
    ContDiffAt ℝ ∞ (annularCoordinate P.block C) p := by
  have hD : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ =>
      varyingDrift P.block C (p.1.2,p.2)) p :=
    (varyingDrift_smooth P.block C (p.1.2,p.2) (norm_pos_iff.mp hq.1) (hq.2.trans_le hρ)).comp p
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hunit : IsUnit (varyingDrift P.block C (p.1.2,p.2)).det := by
    rw [varyingDrift_eq P C ρ hρ ε A p.2 ha]
    exact cuspDrift_unit _ _ hq.1 hq.2
  have hi := (matrix_inverse_smooth _ hunit).comp p hD
  have hl : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ =>
      fun j => Real.log ‖p.1.1 j‖) p := by
    apply contDiffAt_pi.mpr
    intro j
    have hf : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => p.1.1 j) p := by fun_prop
    exact (hf.norm ℂ (hu j)).log (norm_ne_zero_iff.mpr (hu j))
  unfold annularCoordinate Matrix.mulVec dotProduct
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j hj
  exact (((contDiffAt_pi.mp (contDiffAt_pi.mp hi i)) j).mul (contDiffAt_pi.mp hl j))

private def annularVelocity {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (p : ((Fin g → ℂ) × ℂ) × ℝ) : ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => -(2*Real.pi*Complex.I) * p.1.1 j *
    (C.value p.1.2).mulVec (fun i => (annularCoordinate B C p i : ℂ)) j,0),1)

private theorem annularVelocity_smooth {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε)
    (p : ((Fin g → ℂ) × ℂ) × ℝ)
    (hu : ∀ j, p.1.1 j ≠ 0) (hq : 0 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ)
    (ha : p.2 ∈ Set.Icc (-ε) (1+ε)) :
    ContDiffAt ℝ ∞ (annularVelocity P.block C) p := by
  have hc := annularCoordinate_smooth P C ρ hρ ε A p hu hq ha
  have hC (i j) : ContDiffAt ℝ ∞ (fun p : ((Fin g → ℂ) × ℂ) × ℝ => C.value p.1.2 i j) p :=
    ((C.holomorphic i j _ (mem_ball_zero_iff.mpr (hq.2.trans_le hρ))).contDiffAt.restrict_scalars ℝ).comp p
      contDiffAt_fst.snd
  unfold annularVelocity
  refine (ContDiffAt.prodMk ?_ contDiffAt_const).prodMk contDiffAt_const
  apply contDiffAt_pi.mpr
  intro j
  apply ContDiffAt.mul
  · fun_prop
  · unfold Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro i hi
    exact (hC j i).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.mp hc i))

private def realCoverPoint {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (a : ℝ) (ζ : ℂ) (n m : Fin g → ℝ) :
    ((Fin g → ℂ) × ℂ) × ℝ :=
  ((fun j => Complex.exp (2*Real.pi*Complex.I*((n j:ℂ)+
    (periodMatrix B C a ζ).mulVec (fun i => (m i:ℂ)) j)),
    Complex.exp (2*Real.pi*Complex.I*ζ)),a)

private theorem realCover_log {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (a : ℝ) (ζ : ℂ) (n m : Fin g → ℝ) :
    (fun j => Real.log ‖(realCoverPoint B C a ζ n m).1.1 j‖) =
      -(varyingDrift B C (Complex.exp (2*Real.pi*Complex.I*ζ),a)).mulVec m := by
  have hq : Real.log ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = -(2*Real.pi)*ζ.im := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  ext j
  simp only [realCoverPoint, Complex.norm_exp, Real.log_exp, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    sub_zero, zero_sub]
  simp only [varyingDrift, hq, Matrix.mulVec, dotProduct, Pi.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    periodMatrix, Complex.im_sum, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, zero_mul, add_zero, zero_add]
  norm_num
  rw [Finset.mul_sum]
  congr 1
  funext i
  ring

private theorem annularCoordinate_realCover {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    annularCoordinate P.block C (realCoverPoint P.block C a ζ n m) = -m := by
  have hu : IsUnit (varyingDrift P.block C (Complex.exp (2*Real.pi*Complex.I*ζ),a)).det := by
    rw [varyingDrift_eq P C ρ hρ ε A a ha]
    exact cuspDrift_unit _ _ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hζ
  change (varyingDrift P.block C (Complex.exp (2*Real.pi*Complex.I*ζ),a))⁻¹.mulVec
    (fun j => Real.log ‖(realCoverPoint P.block C a ζ n m).1.1 j‖) = -m
  rw [realCover_log, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem realCover_derivative {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    HasDerivAt (fun a => realCoverPoint P.block C a ζ n m)
      (annularVelocity P.block C (realCoverPoint P.block C a ζ n m)) a := by
  have hc := annularCoordinate_realCover P C ρ hρ ε A a ha ζ hζ n m
  have hfun : (fun i => (annularCoordinate P.block C (realCoverPoint P.block C a ζ n m) i : ℂ)) =
      -(fun i => (m i : ℂ)) := by rw [hc]; ext i; simp
  unfold annularVelocity
  rw [hfun, Matrix.mulVec_neg]
  have hu : HasDerivAt (fun a : ℝ => (realCoverPoint P.block C a ζ n m).1.1)
      (fun j => -(2*Real.pi*Complex.I) * (realCoverPoint P.block C a ζ n m).1.1 j *
        (-(C.value (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec (fun i => (m i:ℂ)) j)) a := by
    apply hasDerivAt_pi.mpr
    intro j
    have hP : HasDerivAt (fun a : ℝ => (periodMatrix P.block C a ζ).mulVec (fun i => (m i:ℂ)) j)
        ((C.value (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec (fun i => (m i:ℂ)) j) a := by
      simp only [periodMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      convert! (hasDerivAt_const a _).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const _) using 1
      simp
    have he := (((hasDerivAt_const a (n j:ℂ)).add hP).const_mul (2*Real.pi*Complex.I)).cexp
    convert! he using 1
    simp only [zero_add, realCoverPoint, Pi.add_apply]
    ring
  exact (hu.prodMk (hasDerivAt_const a _)).prodMk (hasDerivAt_id a)

private def toricTransport {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (ρ : ℝ) (a b : ℝ) (p : ToricOpen g ρ) : ToricOpen g ρ :=
  ⟨((fun j => p.val.1 j * Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
    (C.value p.val.2).mulVec (fun i => (annularCoordinate B C (p.val,a) i:ℂ)) j)),p.val.2),
    ⟨fun j => mul_ne_zero (p.property.1 j) (Complex.exp_ne_zero _),p.property.2⟩⟩

private theorem toricTransport_self {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (ρ : ℝ) (a : ℝ) (p : ToricOpen g ρ) :
    toricTransport B C ρ a a p = p := by
  apply Subtype.ext
  simp [toricTransport]

private theorem annularCoordinate_eq {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (p : ToricOpen g ρ) :
    annularCoordinate P.block C (p.val,a) =
      cuspToricCoordinate (restrictedPeriods P C ρ hρ ε A a ha) p := by
  unfold annularCoordinate cuspToricCoordinate
  rw [varyingDrift_eq P C ρ hρ ε A a ha]

private theorem toricTransport_covariant {g : ℕ} {ι : Type u}
    (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (ε : ℝ) (A : FillingData P C ρ hρ ε) (a b : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) (hb : b ∈ Set.Icc (-ε) (1+ε))
    (ℓ : Multiplicative (Fin g → ℤ)) (p : ToricOpen g ρ) :
    toricTransport P.block C ρ a b (@SMul.smul _ _
      (cuspToricAction (restrictedPeriods P C ρ hρ ε A a ha)).toSMul ℓ p) =
    @SMul.smul _ _ (cuspToricAction (restrictedPeriods P C ρ hρ ε A b hb)).toSMul ℓ
      (toricTransport P.block C ρ a b p) := by
  let Da := restrictedPeriods P C ρ hρ ε A a ha
  let Db := restrictedPeriods P C ρ hρ ε A b hb
  let pa := @SMul.smul _ _ (cuspToricAction Da).toSMul ℓ p
  have hc : annularCoordinate P.block C (pa.val,a) =
      annularCoordinate P.block C (p.val,a) + (fun j => (ℓ.toAdd j:ℝ)) := by
    rw [annularCoordinate_eq P C ρ hρ ε A a ha pa,
      annularCoordinate_eq P C ρ hρ ε A a ha p]
    exact cuspToricCoordinate_smul Da ℓ.toAdd p
  have he : (fun j => (annularCoordinate P.block C (pa.val,a) j:ℂ)) =
      (fun j => (annularCoordinate P.block C (p.val,a) j:ℂ)) +
        (fun j => (ℓ.toAdd j:ℂ)) := by ext j; rw [hc]; simp
  apply Subtype.ext
  apply Prod.ext
  · funext j
    change (p.val.1 j * p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j) * cuspUnit Da ℓ.toAdd p.val.2 j) *
      Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (pa.val,a) i:ℂ)) j) =
      (p.val.1 j * Complex.exp (-(2*Real.pi*Complex.I) * ((b-a:ℝ):ℂ) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j)) *
        p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j) * cuspUnit Db ℓ.toAdd p.val.2 j
    rw [he, Matrix.mulVec_add]
    simp only [cuspUnit, Da, Db, restrictedPeriods, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply, Complex.ofReal_sub]
    have hex : -(2*Real.pi*Complex.I) * (a:ℂ) *
        (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j +
        -(2*Real.pi*Complex.I) * ((b:ℂ)-a) *
          ((C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j +
          (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j) =
      -(2*Real.pi*Complex.I) * ((b:ℂ)-a) *
        (C.value p.val.2).mulVec (fun i => (annularCoordinate P.block C (p.val,a) i:ℂ)) j +
        -(2*Real.pi*Complex.I) * (b:ℂ) * (C.value p.val.2).mulVec (fun i => (ℓ.toAdd i:ℂ)) j := by ring
    have hx := congrArg Complex.exp hex
    simp only [Complex.exp_add, neg_mul] at hx ⊢
    convert! congrArg (fun z => (p.val.1 j * p.val.2 ^ ((-P.block).mulVec ℓ.toAdd j)) * z) hx using 1 <;> ring_nf
  · rfl

#print axioms toricTransport_covariant
#print axioms realCover_derivative
#print axioms annularCoordinate_realCover
#print axioms annularVelocity_smooth
end ComplexGeometry.CuspFilling
end
```

## AnnularField.out

SHA-256: `3267486f928eb867add900c7f3e8313c7f67a8d71cf3998d0be98f70bb201d5e`.

```text
'_private._stdin.0.ComplexGeometry.CuspFilling.toricTransport_covariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ComplexGeometry.CuspFilling.realCover_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ComplexGeometry.CuspFilling.annularCoordinate_realCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ComplexGeometry.CuspFilling.annularVelocity_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
