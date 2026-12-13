# Native cusp lattice-kernel collapse at the marked regular point

2026-09-19. CANONICAL — independent review correction accepted by root.
Only the cusp projection-kernel relation is asserted.

## Actual objects and conclusion

### CK0 — actual marked objects, maps and target

Let M be the zero-framed native glued Center, R its actual regular piece,
and C its actual cusp filling piece. Write i_R:R→M and i_C:C→M for the
native quotient inclusions. Let O⊆C be the cusp transition source and
T:O→R the actual zero-framed transition. By definition of the native gluing,

    i_C(z)=i_R(T(z)) for every z∈O.                         (1)

These are the actual maps, not unspecified maps between isomorphic spaces.
At zero framing, O and T agree on their source with the retained local cusp
overlap. No assertion about an off-source extension is required.

The regular family uses the marked lattice L=ℤ⁴, with coordinates numbered
0,1,2,3, and the standard real torus A=ℝ⁴/ℤ⁴. Let B be its actual
path-connected regular parameter space, and let Q:B×A→R be its quotient
map. Its zero-section point over b is r_b=Q(b,0). For v∈L define the
regular period loop, with t∈[0,1], by

    λ_b(v)(t)=Q(b,[t v]).                                  (2)

Here v is first regarded as a real vector. Since [v]=[0], both endpoints
are r_b. The marked regular lattice homomorphism at b takes v to the
based homotopy class of this loop. This is the retained fibre-period
marking, not a newly chosen basis for an abstract fundamental group.

Fix the construction's normalized regular meridian parameter b_*∈B.
Its marked regular point is r_*=Q(b_*,0), and its native marked point is
m_*=i_R(r_*). The native marked lattice image is the homomorphism

    Φ_*(v)=[i_R∘λ_{b_*}(v)] in π₁(M,m_*).                 (3)

The actual cusp projection is κ:L→ℤ², κ(v)=(v₀,v₁).
We prove that κ(v)=0 implies Φ_*(v)=1. We do not claim that all lattice
images, meridians or elements of π₁(M,m_*) are trivial.

## Retained local cusp data and choices

### CK1 — normalized logarithmic parameter and local hypotheses

Use the construction's cusp radius ρ with 0<ρ<1 and its holomorphic local
correction satisfying the retained small-drift bound. The actual cusp
exponential is E(s)=exp(2π i s). Since ρ/2 is positive and nonzero, choose
s=Log(ρ/2)/(2π i), where Log is the complex logarithm. The denominator
2π i is nonzero because π>0 and i≠0. Hence 2π i s=Log(ρ/2), and
E(s)=exp(Log(ρ/2))=ρ/2. Thus 0<|E(s)|=ρ/2<ρ<1 and log|E(s)|<0.
The retained drift estimate at E(s) is bounded by −log|E(s)|/4.
These are the local hypotheses used by the cusp period model below.

### CK2 — retained period coordinates and actual transition

Let b_s∈B be the regular cusp parameter determined by s. Let P_s:ℤ²×ℤ²→ℂ²
be the cusp period-vector map, and A_s its quotient torus. The correspondence
between the regular lattice and these period coordinates is the fixed map

    J(v)=((v₂,v₃),(v₀,v₁)).                               (4)

Let f_s:A_s→C be the actual local fibre map and c_s=f_s(0). On covering
coordinates write F_s:ℂ²→C for the same map before quotienting, so
F_s(z)=f_s([z]). Let L_b:ℝ⁴→ℂ² denote the real-linear period equivalence
of the regular family at b. The retained local period/overlap calculations
give the following actual coordinate identities:

    P_s(J(v))=L_{b_s}(v),                                  (5)
    F_s(z)∈O,
    T(F_s(z))=Q(b_s,[L_{b_s}^{-1}(z)]) for every z∈ℂ².      (6)

The membership in (6) uses that the cusp projection of F_s(z) is E(s)≠0;
it is not an assertion about the entire cusp filling. The transition formula
comes from the period-matching cusp-to-regular coordinate map. At zero
framing the source shear is the identity on this source, so the SAME
formula holds for the native transition T. Equation (5) is the period
agreement with the coordinate order (4); no basis or sign is changed.

### CK3 — retained local projection-kernel contraction

Finally retain the LOCAL cusp nullhomotopy receipt: when κ(v)=0, the loop

    α_s(v)(t)=f_s([t P_s(J(v))])=F_s(t P_s(J(v)))           (7)

in C is homotopic relative its endpoints to the constant loop at c_s.
Indeed κ(v)=0 makes J(v)=((v₂,v₃),0), exactly the integer-period component
covered by that receipt. The homotopy is in C, with the radius,
holomorphicity and drift conditions just specified. It is not already a
homotopy in M and it is not old global simple connectivity. No claim that
C is contractible is made.

## Put the local homotopy into the native Center

### CK4 — native insertion of the local nullhomotopy

Fix v with κ(v)=0. Let H:[0,1]²→C be the retained homotopy, with
H(0,t)=α_s(v)(t), H(1,t)=c_s and H(u,0)=H(u,1)=c_s.
Continuity of i_C implies that i_C∘H is a continuous homotopy in M with
these same boundary conditions mapped by i_C. Thus i_C∘α_s(v) is a null
loop based at i_C(c_s).

### CK5 — actual native regular loop and endpoint identification

We now identify this loop and its basepoint with the regular representatives,
rather than identifying only their abstract groups. For each t, equations
(1), (5), (6) and real-linearity of L_{b_s} give

    i_C(α_s(v)(t))
      = i_R(T(F_s(t P_s(J(v)))))
      = i_R(Q(b_s,[L_{b_s}^{-1}(t L_{b_s}(v))]))
      = i_R(Q(b_s,[t v]))
      = i_R(λ_{b_s}(v)(t)).                                (8)

At z=0 the same formulas give T(c_s)=Q(b_s,0)=r_{b_s}, so
i_C(c_s)=i_R(r_{b_s}). Both endpoints of (8) are therefore the SAME point
of M. Replacing the loop by its pointwise equal representative and using
that endpoint equality turns i_C∘H into a based nullhomotopy of
i_R∘λ_{b_s}(v). No path between unrelated markings is silently inserted.
Consequently this loop has identity class in π₁(M,i_R(r_{b_s})).

## Transport along the same regular zero-section path

### CK6 — fixed-lattice moving square and same-path transport

Choose a path p:[0,1]→B from b_s to b_*, using path connectedness of the
actual regular parameter space. Put q(u)=Q(p(u),0), a path in R from
r_{b_s} to r_*. Its image q_M=i_R∘q is the path used for the target
basepoint change. There is no separate target-path choice.

For completeness, the fibre marking is preserved along this path because
the continuous square

    K(u,t)=Q(p(u),[t v])                                   (9)

has bottom/top loops λ_{b_s}(v), λ_{b_*}(v) and both endpoint edges q:
K(u,0)=K(u,1)=q(u). The equality at t=1 uses v∈ℤ⁴. Reading the boundary
of this square gives, in the group based at r_*,

    [q⁻¹*λ_{b_s}(v)*q]=[λ_{b_*}(v)],                      (10)

where concatenation is written in traversal order. One way to see the
based equality is to attach q⁻¹ before and q after the first loop, and
slide the middle loop across the square (9); the two side edges supply
exactly these tails. The remaining backtracking tails contract relative
endpoints. This is the usual basepoint-change homotopy, here displayed for
the actual fibre loops rather than assumed for an arbitrary marking.

### CK7 — marked native kernel collapse

Applying i_R to (9) gives the identical statement in M with q_M. Thus
basepoint transport takes the identity class just proved at i_R(r_{b_s})
to the class in (3). Explicitly the transported representative is
q_M⁻¹*(i_R∘λ_{b_s}(v))*q_M. Inserting the preceding nullhomotopy contracts
its middle loop to a point, leaving q_M⁻¹*q_M, which contracts by reversing
the path. Hence this transported class is1. By (10) its class is precisely
Φ_*(v), so Φ_*(v)=1, as required.

The choice of s and p is auxiliary: for any permitted choices the argument
ends at the fixed loop class (3) and proves it is1. No independence theorem
for all possible basepoint identifications is needed. This completes the
bounded native cusp-kernel proof.

## Reusable reasoning and limits

Mapping a relative-endpoint homotopy continuously, comparing pointwise-equal
loops with equal endpoints, and natural basepoint transport are FREE topology.
The moving-fibre square is the generic quotient-family calculation for the
retained regular marking. The choice of actual local period data, their
coordinate agreement, the local cusp nullhomotopy and the native zero-source
gluing square are CHARGED inputs. Substantial retained local geometry remains.

No old global lattice-kernel theorem, regular surjection, simple connectivity,
zeroComparison, sphere recognition, H2/H3 vanishing, unproved product or
elliptic relation was used. Native regular surjectivity is a separate branch.
No full lattice collapse, ambient commutativity or pi1 triviality follows here.
The later elliptic marked-whisker route's commutativity/generation prerequisite
remains untouched.

## Separate bounded provenance

Ground1540ad3e; production untouched, other agent owns current Axis5 probes.
BoundaryTopology12686–12700 fixes specialRegularFamilyMarkedPoint and
specialRegularFamilyMarkedLatticeHom at normalizedRegularMeridianBasepoint.
The regularLatticeLoop/period-loop interpretation is19561–19595; its actual
local fibre coordinates and period matching are19524–19650.
κ and J are CuspUniformization.cuspLatticeProjection/sourcePeriodCoordinates
in CuspFilling15907–15926. The radius/data at BoundaryTopology11413–11431
are the shrunk actual cusp family. exists_small_exponential and local
norm/log/drift receipts supply the stated parameter conditions.

Equation (7)'s retained input is
CuspAttaching.nativeFibre_periodLoop_nullhomotopic_of_projection_zero
(BoundaryTopology19653); its historical word native refers to LOCAL cusp
uniformization. fibreCover_mem_overlap and overlap_fibreCover (19690–19753)
are local-source/transition identities, not old global homotopy conclusions.
native_periodVector_sourceCoordinates and quotientMap_nativePeriodVector
provide (5) and the real-linear calculation in (8). Only their local content
is used; inclusion_fibreCover/nativeGlobalPeriodLoop_cast and the old
globalLatticeHom_eq_one_of_projection_zero are not inputs.

CenterFamily.localOverlap_zero_eqOnSource (331–344) identifies exactly the
zero-source transition, not its arbitrary off-source extension. Native
CenterChargedAssembly.localOverlap_regular_chart_square (457–471) expresses
the native quotient relation (1). PeriodFamily.Data.zeroSectionPath and
latticeFundamentalGroupHom_baseChange (19099–19131) record the regular
moving-basepoint square used in (9)–(10). No old ambient carrier map is
needed to form its image under the native i_R.

No mathematical gap found in this bounded coordinate transport. No signature,
API design, code/probe/compiler/build/closure, production edit, child, /tmp
or outward action. Stop at this ordinary DRAFT for different-agent review.

Canonical metadata: historical DRAFT provenance above is retained verbatim;
the accepted normalization correction and root acceptance are recorded in
CENTER_NATIVE_CUSP_KERNEL_REVIEW.md. The accepted corrected text is archived
as CENTER_NATIVE_CUSP_KERNEL_TEXTBOOK_CORRECTED_DRAFT.md, independently of the
untouched original reviewed archive. CK0–CK7 headings/status/this metadata
are the only canonical additions. Axes2–3 are in CENTER_NATIVE_CUSP_KERNEL_DECOMPOSITION.md;
placement and typed alignment remain separate later stages.
