Model: Codex (GPT-6). Reasoning effort: xhigh.

## Amendment 2026-10-26 (review drifts)

Freeze corrections 2026-10-27: Stage 2 accepted the amended mathematics;
Stage-5 C1–C4 metadata corrections are applied at HEAD `736d89df`.
The corrected ledger has 48 changed records and 5 byte-identical
records relative to the previous freeze. The correction receipt and new
hashes are in `ALGEBRA_K3_REVIEW_AMENDMENT_RECEIPT.md`; final independent
GO remains pending. No mathematical statement is changed by these corrections.

Author amendment at HEAD `736d89df66021e9e5dcdb969b663875a822319a6`; independent
Stage-2 acceptance is recorded; final Stage-5 GO is required. The accepted scope is the Stage-6
review's findings 1, 2, 4, 5, 6, 9, 11, 12 and §6 rank 1.

Changed mathematics: P018 removes ambient Hausdorffness and displays the
radius-dependent cutoff; P019 removes compactness of A and topology on the
target set S, retaining closed truncation; P020a/b give the full direct
one-subcap comparison and its inverse and smooth proofs. P017's Hausdorff
boundary-collar statement retains the hypotheses that make compact support
closed. No conclusion is weakened. All other mathematical paragraphs are
unchanged. Positive circuit, forward defect, (x,s)∼(M₀x+c₀,s+1), class +(ℓ,0)
and p=−1 remain fixed.

Every non-paragraph edit: model/effort moved to the first line; this header
inserted; historical correction-list item 3 updated to the direct comparison.
The 2026-10-27 correction updates only header status/counts and the changed-record manifest.
The earlier acceptance applies to the old bytes only. The companion ledger
header lists all changed records and new/retired outputs; the receipt gives
the exact per-record and downstream changes. No other simplification is adopted.

Amendment interface manifest (metadata, not an additional mathematical claim):

Changed ledger records: N01, N02, N03, N04, N05, N06, N07, N08, N09, N10, N11, N12, N13, N14, N15, N16, N17, N18, N19, N20, N21, N22, N23, N24, N25, N26, N27, N28, N29, N30, N32, N33, N34, N35, N36, N37, N38, N39, N40, N43, N44, N45, N46, N48, N49, N50, N51, N53.

Newly recorded outputs:

- N04: `MappingTorus.LatticeModel.Data.affineLift`, `MappingTorus.LatticeModel.Data.monodromy_mem`, `MappingTorus.LatticeModel.Data.monodromy_zpow_linear`, `MappingTorus.LatticeModel.Data.affineLift_zpow_contDiff`, `MappingTorus.LatticeModel.Data.point_eq_point_iff`, `MappingTorus.LatticeModel.Data.projection`, `MappingTorus.LatticeModel.Data.point_surjective`, `MappingTorus.LatticeModel.Data.continuous_point`, `MappingTorus.LatticeModel.Data.isOpenMap_point`, `MappingTorus.LatticeModel.Data.deckGroup`, `MappingTorus.LatticeModel.Data.projection_isQuotientCoveringMap`, `MappingTorus.LatticeModel.Data.torusHomeomorph`, `MappingTorus.LatticeModel.Data.torusHomeomorph_base`.
- N06: `MappingTorus.LatticeModel.Data.section_zpow`, `MappingTorus.LatticeModel.Data.translateMap`, `MappingTorus.LatticeModel.Data.exists_smooth_local_lift`.
- N08: `MappingTorus.LatticeModel.Data.exists_lift`.
- N12: `MappingTorus.LatticeModel.Data.exists_adjust`, `MappingTorus.LatticeModel.Data.interpolate_covariant`.
- N14: `MappingTorus.LatticeModel.Data.descend`, `MappingTorus.LatticeModel.Data.Intertwiner.map_lattice`.
- N16: `MappingTorus.LatticeModel.Data.monodromy_nilpotent`.
- N19: `MappingTorus.LatticeModel.Data.contMDiff_total_of_comp`, `MappingTorus.LatticeModel.Data.untwist_smooth`.
- N22: `MappingTorus.LatticeModel.Data.scaledSection`, `MappingTorus.LatticeModel.Data.familyScaled`, `MappingTorus.LatticeModel.Data.familyCutoff`, `MappingTorus.LatticeModel.Data.familyCutoff_mk`, `MappingTorus.LatticeModel.Data.familyCutoff_joint`.
- N23: `Collar.extendMap`, `Collar.extendMap_apply`, `Collar.extendMap_of_not_mem`, `Collar.extendMap_of_not_mem_image`, `Collar.extendHomeomorph`, `Collar.extendHomeomorph_apply`, `Collar.symm_apply_of_not_mem`, `Collar.extend_family`.
- N26: `Glue.isLocalDiffeomorph_of_openEmbedding`, `Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq`, `Glue.homeomorph_chartAt_eventuallyEq`.
- N28: `Glue.capMap`, `Glue.capMap_apply`, `Glue.capMap_of_not_mem`, `Glue.capMap_of_mem`, `Glue.continuous_capMap`.
- N29: `Glue.compareAlong`, `Glue.compareAlong_inr`, `Glue.pushed_homeomorph_smooth`, `Glue.contMDiff_capMap`.
- N34: `EquivariantAffine.preciseSlices_of_proper`.
- N35: `EquivariantAffine.isOpen_saturation`, `EquivariantAffine.locallyFinite_translates`, `EquivariantAffine.invariant_bump`.
- N37: `EquivariantTranslation.Data.toLatticeData`, `EquivariantTranslation.Data.exists_lift`.
- N38: `EquivariantTranslation.Data.cocycle_real`, `EquivariantTranslation.Data.sectionOf`, `EquivariantTranslation.Data.exists_adjust`, `EquivariantTranslation.Data.interpolate_equivariant`.
- N44: `MappingTorus.torusCongr`, `MappingTorus.torusCongr_mk`.

Retirement-only manifest; these identifiers have no live use below this header:

- `Glue.shrinkHomeomorph`.
- `Glue.shrinkHomeomorph_inl`.
- `Glue.shrinkHomeomorph_inr`.
- `Glue.shrink_smooth`.
- `Glue.compareShrunk`.
- `Glue.compareShrunk_inl`.
- `Glue.compareShrunk_inr`.
- `Glue.compareShrunk_smooth`.
- `EquivariantAffine.interpolate`.
- `EquivariantAffine.smooth_interpolation`.
- `Glue.shrinkCap`.
- `Glue.shrinkCap_of_mem`.
- `Glue.shrinkCap_val`.

The four conditional candidates at N04/N14/N22/N27 remain active because K4 and K5 quote them.

# LIB_MAPPING_TORUS_TRANSLATIONS — accepted canonical ordinary mathematical proof

2026-10-21. Accepted after the independent ordinary mathematical review whose
verdict was **ACCEPT WITH LISTED CORRECTIONS**. All four numbered corrections
are incorporated.

Original draft: [LIB_MAPPING_TORUS_TRANSLATIONS_TEXTBOOK_DRAFT.md](LIB_MAPPING_TORUS_TRANSLATIONS_TEXTBOOK_DRAFT.md),
SHA-256 `d0ffb6275076092b39fefc576238e8d9cb61c826aaff4fb60da5f875da23cc46`.

Independent review: [LIB_MAPPING_TORUS_TRANSLATIONS_TEXTBOOK_REVIEW.md](LIB_MAPPING_TORUS_TRANSLATIONS_TEXTBOOK_REVIEW.md),
SHA-256 `c219edaa7846675d23f59fa7d2ab24d576da3a16cac481d76740f99021d5809a`.

Corrections incorporated:

1. **P002a:** identifies “The completed center,” Construction `con:center`,
   the three named shear/overlap equations in `~/S6-three-steps-V8.tex`,
   and the exact full-defect and isotopy receipt for K4 N5, with the existing
   native anchors and K5 consumption distinguished from future formal results.
2. **P003a–P003b:** supplies the Hausdorffness, second countability, compactness,
   and smooth-chart arguments for the torus and its affine mapping torus;
   the covering-lifting discussion retains its own stable sub-label.
3. **P020–P020b:** separates agreement on the entire overlap from agreement
   only on an inner end. The review-drifts amendment below replaces the
   earlier intermediate-gluing construction by direct pasting on one open subcap.
4. **P025:** requires the peripheral parametrization to be continuous, and
   smooth for smooth restriction, and exhibits the continuous lifted defect.

The review's classification is also recorded explicitly: P030 and the native
part of P031 are CHARGED applications, the abstract span reparametrization is
FREE, and P029/P032 are metadata. These native applications do not belong in
the generic library.

Rejected corrections: **none**. Paragraphs P001–P032 retain their identifiers;
P002a, P003a–P003b and P020a–P020b are the added sub-labels. The original proof
follows with exactly these corrections and classification annotations. Its
historical author-draft and pending-acceptance status is superseded by this
header. Acceptance freezes ordinary mathematics only: it does not certify the
new decomposition, typed Lean signatures, a complete Lean implementation, or
the separate native global gauge-image and filled-cap extension conclusions.

# LIB_MAPPING_TORUS_TRANSLATIONS

Ordinary mathematical proof, 21 October 2026. Author: Codex (GPT-6), xhigh.
The general mathematics of P001–P028 is FREE; P002a is a CHARGED application
specification. P029 is source-status metadata. P030 is CHARGED; P031 combines
a FREE reparametrization with its CHARGED native application. None introduces
a native premise into a FREE theorem. Paragraph labels are stable. This text is an author proof, not a
claim of independent acceptance or of complete Lean formalization.

## Conventions and outputs

**P001 — Inputs and additional convention.** Let Λ be a free abelian group of
finite rank, E = Λ ⊗ℤ ℝ, and T = E/Λ, with quotient map q. Equivalently Λ may be
a specified full lattice in a finite-dimensional real vector space E. Extend
M ∈ Aut(Λ) real-linearly to E and write M also for its induced automorphism of
T. Fix c ∈ E. Our mapping torus is

\[
 A_{M,c}=(T\times\mathbb R)/\langle D_c\rangle,
 \qquad D_c(x,s)=(Mx+q(c),s+1).
 \tag{1}
\]

Its base is S = ℝ/ℤ, with positive circuit s ↦ s+1. Products apply the rightmost
map first. **Additional choice, made explicit:** “translation isotopy” means
an isotopy over the identity of S all of whose maps are fibrewise translations;
both evaluation and inverse evaluation are jointly continuous. In the smooth
version these evaluations are smooth. We use the **forward defect**
b(s+1)−Mb(s), and σ denotes its whole class in Λ/(I−M)Λ. An attachment defect
always refers to a stated reference and direction of comparison. The only
nilpotent used below is N_Λ=M−I, extended to E; the library's field named
`nilpotent` is assigned a separately specified sign in P027.

**P002 — Outputs.** The following numbering is the interface of this text.

| Output | Statement | Proof |
|---|---|---|
| O1 | The full integral defect, its additivity and naturality, and the bijection between translation-isotopy classes and Λ/(I−M)Λ | P004–P012 |
| O2 | Square-zero polynomial representatives, integer iterates, and affine untwisting, including its direction | P013–P016 |
| O3 | Cutoff extension of a zero-class difference, the closed-end variant, and compatibility with gluing | P017–P020 |
| O4 | Equivariant affine sections by partition of unity, including smooth sections and the cocycle restriction formula | P021–P025 |
| O5 | The exact inverse-monodromy dictionary for `Basic`, `TranslationCocycle`, and `SquareZeroWinding` | P026–P031 |

There are no predecessor K-packets and no inputs from an old analytic center.
The background results are covering-space lifting, partitions of unity, and
the elementary topology of a quotient by a discrete lattice. Their statements
and the specific uses needed here are included below.

**P002a — Project use and receipt (CHARGED application specification).** In `~/S6-three-steps-V8.tex`, the immediate application is the subsection “The completed center,” Construction `con:center`, particularly `eq:shear-function`, `eq:shear-equivariance`, and `eq:framed-cusp-overlap` (source lines 700–736). With the fixed native lattice, affine cusp shift and positive peripheral coordinate, the new native receipt supplied to K4 output N5 is the following statement. The map
\[
\chi:\Lambda/(I-M_0)\Lambda\longrightarrow\mathbb Z^2,
\qquad [(a,b,c,d)]\longmapsto(a,b)
\]
is an isomorphism; the full relative defect of `Center.Native.cuspShearHomeo ℓ`, relative to the retained zero attachment in the forward direction, satisfies
\[
\chi\bigl(\partial(\texttt{cuspShearHomeo}\ \ell)\bigr)=(\ell,0).
\]
Two continuous native translation attachments have the same full class if and only if their difference is isotopic to the identity through translations; for smooth attachments the isotopy is smooth. Under O3’s collar and overlap hypotheses this difference extends on the exterior and yields the corresponding homeomorphism, or smooth gluing comparison. The affine-to-linear identification is the map subtracting \(p_{c_0}(s)\), as in O2. The existing Lean anchors are `Center.Native.shearVector_succ`, `Center.Native.cuspShearHomeo`, `Center.Native.ToricCap.isotopy_add_one`, and `Center.Native.CuspCapData.capInclusion_collar`. No declaration for the full defect/isotopy receipt exists in the inspected modules at HEAD; the new receipt is a mathematical target for subsequent formalization, not a theorem already provided by those anchors. O4 supplies the general cocycle-realization and peripheral-restriction inputs for K4 N5; the native gauge-image calculation remains K4’s conclusion. O3 and O4 are also inputs to K5’s smooth filling-gauge argument. Neither K4 nor K5 is assumed here, and K3 does not supply their filled-cap extension theorem.

## Translation sections and their full defect

**P003 — Quotients and lifts.** The map q:E→T is a smooth covering map. Indeed,
choose a ball B about zero so small that (B−B)∩Λ={0}. Its lattice translates
are disjoint, q is open, and q restricts to a diffeomorphism on each translate
of B. Translates of these quotient balls cover T. The D_c action on T×ℝ is
free, and its integer translates of a compact set meet that set for only
finitely many integers, by the time coordinate. On time intervals of length
less than one the quotient has the product charts of T×ℝ. The following
separation, countability and compactness argument completes the construction.
Its map to S is a torus bundle.

**P003a — Separation, countability and compactness (FREE).** A lattice basis identifies \(E\) with \(\mathbb R^n\) and \(\Lambda\) with \(\mathbb Z^n\). In particular \(\Lambda\) is closed and discrete. If \(x-y\notin\Lambda\), sufficiently small neighborhoods of \(x\) and \(y\) have differences avoiding \(\Lambda\); their images under the open map \(q\) are disjoint. Thus \(T\) is Hausdorff. Images of a countable basis of \(E\) form a countable basis of \(T\), and the image of a closed fundamental parallelepiped is all of \(T\), proving compactness. The mapping-torus quotient map is open, since the saturation of an open set is the union of its deck translates. Points with different images in \(\mathbb R/\mathbb Z\) have disjoint neighborhoods pulled back from that Hausdorff circle. Points with the same base image may be represented at one real time; if distinct, choose disjoint neighborhoods of their torus coordinates and a common time interval of length less than one. The images of these two product neighborhoods are disjoint, since a deck relation between their times must have exponent zero. Hence \(A_{M,c}\) is Hausdorff. Images of a countable product basis make it second countable. The time-strip quotient charts are smooth, and their changes of coordinates are restrictions of the smooth affine deck maps. Finally \(T\times[0,1]\) is compact and maps onto the quotient. This proves that \(A_{M,c}\) is a compact smooth manifold of dimension \(n+1\).

**P003b — Covering lifts (FREE).** We use the covering lifting theorem in this form: a map from a connected,
locally path-connected, simply connected space into T has a unique lift after
one value in its fibre has been chosen. For the domains ℝ, ℝ×[0,1], and products
with a real interval this also follows directly by lifting paths through the
balls just described. Path homotopies lift by subdividing the homotopy square
into sets mapping into covering charts; uniqueness on overlaps makes the
endpoint independent of the path. This constructs a continuous lift locally
by an inverse branch. If the original map is smooth on a manifold, including
a manifold with boundary, these local inverse branches make the lift smooth.
Two lifts on a connected domain differ by one constant vector in Λ.
The general lifting criterion is Hatcher, *Algebraic Topology*, Proposition
1.33 and the covering homotopy property in §1.3
([author's text](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)).

**P004 — Translation sections (FREE).** A continuous function f:ℝ→T defines

\[
 H_f[x,s]=[x+f(s),s]
 \tag{2}
\]

on A_{M,c} if and only if

\[
 f(s+1)=Mf(s).
 \tag{3}
\]

When it does, H_f is a homeomorphism with inverse H_{−f}. The translation
sections form an abelian group under addition, with H_{f+g}=H_f∘H_g. Every
fibrewise translation over the identity of S arises this way, uniquely.

*Proof.* The two lifts H_fD_c and D_cH_f have the same time coordinate and
fibre coordinates differing by f(s+1)−Mf(s). Two points at the same real time
represent the same point of (1) exactly when their T coordinates agree: any
relating deck power must have exponent zero. This proves the equivalence.
The quotient topology proves continuity, and subtraction gives the inverse.
Pulling a fibrewise translation back to ℝ trivializes the bundle; its value
at the zero of each trivialized fibre is f(s), proving the last statement.
The identical argument with an extra parameter proves joint continuity of
maps and inverses. Smooth statements follow in the product charts. Notice
that c cancels completely. ∎

**P005 — Integral defect and change of lift (FREE).** Lift f to b:ℝ→E. Then

\[
 d_b=b(s+1)-Mb(s)\in\Lambda
 \tag{4}
\]

is independent of s. Replacing b by b+λ, λ∈Λ, changes d_b to
d_b+(I−M)λ. Consequently

\[
 \partial f=[d_b]\in C_M:=\Lambda/(I-M)\Lambda
 \tag{5}
\]

is well defined.

*Proof.* P003 supplies the lift. Equation (3) makes (4) lattice-valued.
Continuity and connectedness make it constant, since Λ is discrete. All other
lifts have the stated form by P003, and substitution gives the formula. ∎

**P006 — Additivity and the exact zero criterion (FREE).** The function ∂ is a
homomorphism from translation sections to C_M. Moreover ∂f=0 if and only if f
has a continuous lift v with **exact** covariance v(s+1)=Mv(s).

*Proof.* Add lifts to compute the defect of a sum; negate a lift for the
inverse. If d_b=(I−M)λ, the lift v=b−λ has defect zero. Conversely an exactly
covariant lift has d_v=0. Smooth f has a smooth such lift by P003. ∎

**P007 — Every integral class occurs, smoothly (FREE).** For any d∈Λ there is
a smooth b:ℝ→E with b(s+1)=Mb(s)+d and b(0)=0. Thus ∂ is surjective in both
the continuous and the smooth category, for arbitrary M.

*Proof.* Choose a smooth function η:[0,1]→[0,1] that is zero near 0 and one
near 1. Such a function is a smooth cutoff on an interval (obtained, for
example, by integrating and normalizing a nonnegative smooth bump on (0,1)).
Set b(t)=η(t)d on [0,1]. Let F_d(v)=Mv+d, and define
b(t+j)=F_d^j(b(t)) for every j∈ℤ, using the inverse affine map for negative
j. At an integer the values from both sides agree because b(1)=F_d(b(0)).
They are constant on a neighborhood on either side, with that same value,
so all derivatives agree too. This gives a smooth function on ℝ satisfying
the desired equation. Reducing modulo Λ gives (3) with defect d. ∎

**P008 — Isotopy invariance (FREE).** A translation isotopy preserves ∂.

*Proof.* Write its section as f(s,u), u∈[0,1]. This is jointly continuous by
P004, and lifts on the simply connected strip to b(s,u). The lattice-valued
function b(s+1,u)−Mb(s,u) is continuous on the connected strip, hence constant.
Its class computes ∂ at both endpoints. Smooth isotopies are included. ∎

**P009 — Completeness of the invariant (FREE).** Two continuous translation
sections f_0,f_1 are translation-isotopic exactly when ∂f_0=∂f_1. If both
sections are smooth, their equality of classes is equivalent to a smooth
translation isotopy. Therefore, as groups,

\[
 \{\text{translations of }A_{M,c}\}/\text{translation isotopy}
       \;\cong\; C_M.
 \tag{6}
\]

*Proof.* Necessity is P008. For sufficiency choose lifts b_0,b_1. Equality of
classes gives d_1−d_0=(I−M)λ. Set b′_1=b_1−λ, without changing f_1.
Now b_0 and b′_1 have the same exact defect d_0. Put
b_u=(1−u)b_0+ub′_1. Its defect is
d_0 for every u, so H_{q(b_u)} descends. Its inverse subtracts q(b_u), jointly
continuously, and smoothly for smooth inputs. This is the required isotopy.
Surjectivity and compatibility with the group operation follow from P006–P007.
In particular an exactly covariant v contracts by uv. ∎

**P010 — Radius parameters (FREE).** Let J be a nonempty real interval and
f:ℝ×J→T a jointly continuous family satisfying (3) for each radius r. It has
a lift b on ℝ×J. Its defect is one d∈Λ independent of both s and r. If its
class is zero, one lattice correction produces v(s+1,r)=Mv(s,r) for all r,
and uv gives a joint isotopy. Two such families with equal classes have a
joint translation isotopy. All assertions hold smoothly for smooth data.

*Proof.* The domain is contractible and locally path-connected. Apply P003
and the connectedness argument of P005, then P006 and P009. For a
disconnected parameter domain the assertion is made separately on each
component; no lift is claimed for an arbitrary nonsimply connected parameter
space. No boundedness at a missing endpoint of J is needed. ∎

**P011 — Naturality and what a character detects (FREE).** Let L:E→E′ be a
linear lattice isomorphism with LM=M′L, and let a∈E′ satisfy
Lc+a=M′a+c′ modulo Λ′. The affine change x↦Lx+q′(a) induces
A_{M,c}→A_{M′,c′}. Conjugating H_f gives H_{Lf}, and
∂(Lf)=L_*∂f under the induced isomorphism C_M→C_{M′}.
If γ:Λ→ℤ satisfies γM=γ, it induces a homomorphism C_M→ℤ,
[d]↦γ(d); this can discard part of the defect.

*Proof.* Check (1) on representatives; conjugation cancels the constant a.
The lift Lb has defect Ld_b. Finally γ(I−M)=0 proves the character statement.
For example take Λ=ℤ² and M=I. The class (0,1) in C_M=ℤ² is nonzero but the
first-coordinate character vanishes on it. More generally C_M may have
torsion: for Λ=ℤ and M=−I it is ℤ/2. No rationalization or assumption that
the image (I−M)Λ is saturated belongs in (5). ∎

**P012 — Reference and isotopy scope.** For two attachments whose stated
relative comparison is H_f, their full relative defect is ∂f. Reversing the
comparison negates it, and composing with H_g adds ∂g. Equation (6) classifies
translations with the retained base and reference; it does not classify all
self-homeomorphisms of a boundary or all fillings. We make no assertion about
unrestricted isotopy. The affine shift c is not itself an integral defect;
only a separately specified translation section has the class (5).

## Square-zero polynomials and affine untwisting

**P013 — The polynomial identity (FREE).** Assume N_Λ²=0, with N_Λ=M−I. For
v∈E define

\[
 p_v(s)=sv+\binom{s}{2}N_\Lambda v,
 \qquad \binom{s}{2}=\frac{s(s-1)}2.
 \tag{7}
\]

Then p_v(0)=0, p_v(1)=v, and

\[
 p_v(s+1)=Mp_v(s)+v.
 \tag{8}
\]

*Proof.* N_Λp_v(s)=sN_Λv because N_Λ²=0, whereas
\(\binom{s+1}{2}-\binom{s}{2}=s\). Subtracting Mp_v(s) from p_v(s+1)
leaves exactly v. ∎

**P014 — All integer powers and integral defects (FREE).** For every j∈ℤ,

\[
 M^j=I+jN_\Lambda,\qquad
 p_v(s+j)-M^jp_v(s)=jv+\binom j2N_\Lambda v.
 \tag{9}
\]

The second term on the right is integral when v∈Λ, including for negative
j, because j(j−1) is even. Thus q(p_d) is a smooth translation section of
class [d] for every d∈Λ. Its integer multiple ℓ has class ℓ[d].

*Proof.* (I+aN_Λ)(I+bN_Λ)=I+(a+b)N_Λ, and I−N_Λ is the inverse of I+N_Λ.
This proves the first identity for all integers. Use
\(\binom{s+j}{2}=\binom{s}{2}+js+\binom j2\) in (7) for the second.
Since M preserves Λ, so does N_Λ. Consecutive integers have even product,
proving integrality. Equation (8), P005, and P006 give the final claims. ∎

**P015 — Affine untwisting (FREE).** Put k_c=p_c, and u_c=−k_c. Then

\[
 k_c(s+1)=Mk_c(s)+c,\qquad u_c(s+1)=Mu_c(s)-c.
\]

The maps

\[
 U_c:A_{M,c}\longrightarrow A_{M,0},\quad
 U_c[x,s]=[x-q(k_c(s)),s],
 \qquad
 U_c^{-1}[y,s]=[y+q(k_c(s)),s]
 \tag{10}
\]

are mutually inverse smooth bundle isomorphisms. They preserve every
translation section: U_cH_fU_c^{-1}=H_f, so the full defect is unchanged.
All these formulas commute with linear lattice isomorphisms intertwining M
and carrying the indicated vectors c,d to their counterparts.

*Proof.* At a deck-related point the translated fibre coordinate is
Mx+q(c)−q(k_c(s+1))=M(x−q(k_c(s))). This proves descent in the stated direction.
The opposite formula descends in reverse, and the two are inverse already
on lifts. Smoothness holds in the quotient charts. Fibre translations commute,
which proves the conjugacy assertion. Linearity proves naturality. ∎

**P016 — Constant conjugacy is a different question (FREE).** A constant torus
translation x↦x+q(a) conjugates x↦Mx+q(c) to x↦Mx exactly when
c+(I−M)a∈Λ. Such a conjugacy exists if and only if
c∈(I−M)E+Λ. There is no such requirement for (10).

*Proof.* Its conjugated map is x↦Mx+q(c+(I−M)a). The equality criterion in T
gives the assertion. The sum (I−M)E+Λ is stable under negation. ∎

More generally arbitrary M admits smooth affine untwisting, with the same
proof as P007 using d=c∈E and the recurrence k(s+1)=Mk(s)+c. Integrality is
unneeded for k because source and target differ by c. Square zero supplies
the distinguished polynomial (7), rather than a hypothesis for existence.
The map (10) is between two different mapping tori; scaling k does not in
general define a self-isotopy of one fixed mapping torus.

## Collars and gluing

**P017 — Cutoff on a product collar (FREE).** Suppose ∂f=0. Let v be an exact
lift from P006, and let χ:[0,a)→[0,1] be continuous, equal to one near 0 and
zero for r≥b, with 0<b<a. On A_{M,c}×[0,a) the formula

\[
 K_u([x,s],r)=([x+q(u\chi(r)v(s)),s],r),\qquad 0\le u\le1,
 \tag{11}
\]

is an isotopy, equal to H_f×id near the boundary at u=1 and equal to the
identity for r≥b. It preserves angle and radius. For smooth f and χ it is
smooth. Conversely, a family of fibrewise translations on a product collar
joining H_f to the identity has ∂f=0.

*Proof.* Exact covariance is preserved by multiplication by uχ(r), since
that scalar does not depend on s. Hence (11) descends by P004. Subtraction
gives its jointly continuous inverse. The converse is P008 with radius as
the isotopy parameter. For a nonzero integral defect, scalar multiplication
would have defect uχ(r)d, which need not be in Λ. Thus adjusting the lift
before applying a cutoff is essential. ∎

If i:A_{M,c}×[0,a)→Y is a boundary collar in a Hausdorff space, this isotopy
extends by the identity on the rest of Y. The possible support is contained
in i(A_{M,c}×[0,b]), a compact and hence closed subset of the collar image.
Near its outer seam the formulas are already the identity. Thus the local
formulas and their inverses paste continuously. Smooth collars give smooth
extensions. No assumption about a singular filled fibre is involved.

**P018 — Cutoff of a radius-dependent correction on an open end (FREE).**
Let e:A_{M,c}×(0,a)→O be an open embedding into a topological space. Suppose
for some d<a the set e(A_{M,c}×(0,d]) is closed in O. Let a translation family
f(s,r) have class zero on this whole end. Choose 0<b<d and a continuous
cutoff χ(r) equal to one for r≤b and zero on a neighborhood of [d,a).
For a joint exact lift v supplied by P010, define
\[
K_u([x,s],r)=([x+q(u\chi(r)v(s,r)),s],r)
\]
on the end and use the identity outside it. The product-collar formula of
P017 is its specialization to a lift independent of r. This defines an isotopy of O whose endpoint
agrees with the prescribed translation on every r≤b. It preserves the stated
angle-radius map. Smooth data give a smooth isotopy of a smooth O.

*Proof.* Descent and inverses follow as in P017. At a point outside the end,
the complement of the closed set e(A×(0,d]) is a neighborhood on which every
map and inverse is the identity. This proves continuity there, also jointly
in u. Inside the end the formula is continuous, including the cutoff seams.
The same neighborhood argument proves smoothness. No bound on v as r→0 is
required because r=0 is absent from O; no extension across r=0 is asserted. ∎

**P019 — Extension of an entire end family from one boundary isotopy (FREE).**
For an open embedding e:A×(0,a)→O of topological spaces with the closedness
condition of P018, fix any set S and map p:A→S. Compactness of A and
separation of O are not required. Suppose each J_r:A→A is a homeomorphism
preserving p, its evaluations and inverses
are jointly continuous in r, and J_b is isotopic over S to the identity.
Then a homeomorphism K of O preserves angle and radius, agrees with J_r
for r≤b, and is the identity off a slightly larger end, provided b is chosen
below a radius for which the closedness condition holds.

*Proof.* Choose b<d<a with that condition and an isotopy I_u from id to J_b.
Use J_r for r≤b, I_{χ(r)} for b≤r≤d with χ(b)=1 and χ=0 near d, and id
elsewhere. The definitions agree at b, and inverse evaluations give inverse
maps with the same continuity. Closedness gives continuity off the end as
in P018. This elementary pasting is a continuous assertion: smooth pasting
at b would require matching the radius dependence. For translation families
the smooth result is already supplied by P018. ∎

**P020 — Relative attachments and compatible quotient maps (FREE).** Let two
gluings of a common exterior O and a common cap C have attachments
φ_0,φ_1 from the same boundary collar in C into O, preserving its radius.
Assume φ_1=Kφ_0 on the **entire specified overlap**, where K is a homeomorphism
of O. Then K on O and id on C induce a homeomorphism of the glued spaces,
in the direction from the φ_0-gluing to the φ_1-gluing. The same assertion
holds for smooth manifold gluings and compatible smooth maps.

*Proof.* A generating identification y∼φ_0(y) maps to y∼Kφ_0(y)=φ_1(y).
The universal property of the quotient gives a continuous map. Applying
the identical argument to K^{-1} and id gives its inverse. Smoothness is
local in the gluing charts. ∎

**P020a — Comparison along one open subcap (FREE).** Let A, O and C be
topological spaces, let e₀,e₁:A→O be continuous, and let i:A→C be an open
embedding. Write Xⱼ for the quotient of O ⊔ C generated by eⱼ(a)∼i(a),
and write jⱼ:O→Xⱼ and kⱼ:C→Xⱼ for the quotient inclusions. Let C′⊆C
be open with C′∪i(A)=C. Suppose K:O→O is a homeomorphism and

\[
e_1(a)=K(e_0(a))\qquad\text{whenever }i(a)\in C'. \tag{11a}
\]

Then there is a homeomorphism F:X₀→X₁ satisfying F j₀=j₁K and
F(k₀(c))=k₁(c) for every c∈C′. No separation axiom is required.
For smooth spaces with the gluing atlases, the comparison is a
diffeomorphism if both eⱼ are smooth, i is a local diffeomorphism,
K and K⁻¹ are smooth, and the inclusions of each piece into each gluing
are local diffeomorphisms for these atlases.

For an open-end application, parametrize A by A_{M,c}×(0,a). The zero-class
discrepancy and P018's closed truncation give K with (11a) for radii at most
b. It is enough to supply an open C′ with C=C′∪i(A) whose preimage under i
lies in 0<r<b. Restriction then gives (11a) on the entire intersection.
Neither the existence of C′ nor this cover condition follows from the cutoff.

**P020b — Proof of the one-subcap comparison (FREE).** On the open set
i(A) define h₁(i(a))=j₁(K(e₀(a))). The embedding is injective, so this is
well defined, and its inverse onto i(A) is continuous, so h₁ is continuous
there. On C′ define h₂(c)=k₁(c). If c=i(a) also lies in C′, (11a) and the
defining identification in X₁ give

\[
h_1(c)=j_1(K(e_0(a)))=j_1(e_1(a))=k_1(i(a))=h_2(c).
\]

The two definitions therefore give one function h:C→X₁. It is continuous:
for an open subset V⊆X₁, each of h⁻¹(V)∩i(A) and h⁻¹(V)∩C′ is open in
its respective open domain, hence open in C; their union is h⁻¹(V).
In particular h(i(a))=j₁(K(e₀(a))) for every a, even when i(a)∉C′.
Thus the continuous maps j₁K on O and h on C identify every generating
pair e₀(a)∼i(a). They induce a continuous F:X₀→X₁ by the quotient
topology. Their formulas give the two asserted restrictions of F.

For the inverse, equation (11a) implies e₀(a)=K⁻¹(e₁(a)) on i⁻¹(C′).
Repeat the same construction, exchanging e₀ with e₁ and K with K⁻¹,
to obtain a continuous G:X₁→X₀. On O, GF j₀=j₀K⁻¹K=j₀.
For c∈C′, GF k₀(c)=k₀(c), since both maps fix the corresponding cap
inclusion. For c=i(a),

\[
GF(k_0(i(a)))=G(j_1(K(e_0(a))))=j_0(e_0(a))=k_0(i(a)).
\]

Every c belongs to C′ or i(A), so this proves GF=id on both generating
pieces and hence on X₀. Exchanging the indices proves FG=id on X₁.
The maps are therefore inverse homeomorphisms.

For smoothness, near a point i(a) the map h is the composition j₁∘K∘e₀∘i⁻¹;
the local inverse of i is smooth by the local-diffeomorphism hypothesis.
Near a point of C′ it is k₁. These formulas agree on their intersection,
so h is smooth everywhere. The two restrictions of F to the source pieces
are consequently smooth. Every point of X₀ has a representative in one
piece; the local inverse of that piece's inclusion then expresses F locally
as a composition of smooth maps. Hence F is smooth. Apply the same argument
to e₁ and K⁻¹ to prove that G is smooth.

Equality of defect classes supplies the zero-class discrepancy by P006.
The open-subcap and closed-end conditions must still be verified in each
application. For boundary attachment, P017 applies on the boundary or on
a subcollar where its endpoint has the required agreement. The argument
extends a specified translational difference; it does not assert an
extension for an arbitrary integral linear centralizer or a prescribed
formula on an entire punctured singular cap. ∎

## Equivariant affine sections

**P021 — Finite affine averages (FREE).** Let H be a finite group acting
affinely on a real vector space E, with action α_h(v)=R_hv+λ_h. Then

\[
 c_H=\frac1{|H|}\sum_{h\in H}\alpha_h(0)
 \tag{12}
\]

is fixed by H. More generally affine maps preserve weighted sums whose
weights sum to one.

*Proof.* For such weights t_i, α(Σt_iv_i)=Σt_iα(v_i) because Σt_i=1.
Apply this to (12). Left multiplication by any a∈H permutes the summands
α_aα_h(0)=α_{ah}(0), proving invariance. No invariant inner product or
unitarity of the representation is required. ∎

**P022 — Continuous equivariant affine sections (FREE).** Let a discrete
group G act by homeomorphisms on a space U. Assume Q=U/G is Hausdorff and
paracompact, and every u∈U has an open neighborhood V such that its stabilizer
H is finite, HV=V, and gV∩V=∅ whenever g∉H. Let R:G→GL(E) be a
finite-dimensional real representation, and let λ:G→E satisfy

\[
 \lambda_{gh}=\lambda_g+R_g\lambda_h.
 \tag{13}
\]

There exists a continuous h:U→E such that

\[
 h(gu)=R_gh(u)+\lambda_g.
 \tag{14}
\]

Any two such sections are joined by affine interpolation through sections
satisfying (14).

*Proof.* Equation (13) says that α_g(v)=R_gv+λ_g is an action. On V take the
constant c_H from P021. Define h_V(gv)=α_g(c_H) on the saturation GV. If
gv=g′v′ with v,v′∈V, then g′^{-1}g∈H; H fixes c_H, so this is well defined.
Distinct coset translates of V are disjoint open sets, so the map is locally
constant and in particular continuous. It is equivariant on GV.

The sets W_V=π(V), where π:U→Q is the quotient map, form an open cover: π is
open since the saturation of an open set is open. Choose a locally finite
partition of unity {ψ_i} on Q with closed supports contained in respective
W_i. Such a partition exists on every Hausdorff paracompact space. Pull the
weights back along π. Define

\[
 h(u)=\sum_i\psi_i(\pi(u))h_i(u).
 \tag{15}
\]

Each product is extended by zero outside π^{-1}W_i. This extension is
continuous because its weight's closed support lies in W_i: around a point
outside W_i that weight is identically zero. Locally only finitely many
terms occur. The weights are G-invariant and sum to one, so P021 shows
h(gu)=α_g(h(u)). Affine interpolation preserves this equation for the same
reason. This proves existence and uniqueness up to equivariant homotopy,
without choosing a canonical section. ∎

For completeness, the partition theorem uses normality of Hausdorff
paracompact spaces: choose a locally finite refinement and a shrinking of
the cover, choose continuous nonnegative functions equal to one on the
smaller closed sets and supported in the larger opens by Urysohn's lemma,
and divide by their locally finite positive sum. The pinned generic
formal theorem is `PartitionOfUnity.exists_isSubordinate`
([Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/PartitionOfUnity.html#PartitionOfUnity.exists_isSubordinate)).
Only this topological partition theorem is taken from that reference; the
affine averaging and equivariance arguments above are proved here.

**P023 — Smooth strengthening (FREE).** Suppose U is a finite-dimensional
Hausdorff second-countable smooth manifold, G acts smoothly and properly
(discrete G), and Q is Hausdorff and paracompact. Then the section in P022
can be chosen smooth, and smooth sections can be joined by smooth affine
interpolation.

*Proof.* Properness implies finite stabilizers and the precise invariant
neighborhoods used in P022. To see the latter, first take a relatively
compact neighborhood of u. Only finitely many translates can meet its
closure; shrink it to avoid the finitely many elements not fixing u, then
intersect its stabilizer translates. Such neighborhoods may be chosen
relatively compact, and can be shrunk further at will.

We explain the smooth invariant partition needed in (15), without assuming
that Q is a manifold. Cover Q by images W_i of relatively compact precise
slices V_i. Paracompactness and shrinking give a locally finite open
refinement {O_j}, with closures contained in corresponding W_{i(j)},
and closed sets F_j⊂O_j that still cover Q. The W_i have compact closures
because the slices are relatively compact, so each F_j is compact. On
V_{i(j)}, the inverse image of F_j is compact and lies in the open inverse
image of O_j:
V_i/H_i→W_i is a homeomorphism, and quotient by a finite group is proper.
Choose a nonnegative smooth bump β_j on V_{i(j)} equal to one on that compact
set and with compact support inside the inverse image of O_j. Average β_j
over H_{i(j)} to make it invariant. Extend it to GV_{i(j)} by translates,
and then by zero to U. This is smooth: translates are disjoint modulo H_i,
and the compact support inside a slice makes zero extension smooth at its
boundary; properness makes the family of translates locally finite.
Denote the resulting invariant function by b_j. Its support projects into
O_j. Thus {b_j} is locally finite on U and its sum is everywhere positive,
since the F_j cover Q. Normalize to obtain invariant smooth weights
b_j/Σ_kb_k, subordinate to the saturated slices. Use the local constant
affine sections of P022 with these weights. Their sum is smooth and obeys
(14). Interpolation is smooth as well. ∎

**P024 — Integral cocycles classify global translation sections (FREE).**
In addition to P022 assume U is nonempty, connected, locally path-connected,
and simply connected, and R preserves Λ. Consider continuous maps f:U→T
with f(gu)=R_gf(u). Their equivariant homotopy classes are naturally

\[
 H^1(G,\Lambda):=
 \{d:G\to\Lambda\mid d_{gh}=d_g+R_gd_h\}
 /\{g\mapsto(I-R_g)\mu:\mu\in\Lambda\}.
 \tag{16}
\]

Here (16) is the definition, so no separate group-cohomology theorem is
being assumed. In the smooth setting of P023 the same classification holds
for smooth sections and smooth equivariant homotopies.

*Proof.* Lift f to b:U→E. For each g,
d_g=b(gu)−R_gb(u) is lattice-valued and constant on connected U. Evaluating
at gh proves its cocycle identity. Changing b by μ changes d_g by
(I−R_g)μ. A homotopy lifts on U×[0,1] and has constant d_g for each g, proving
invariance. Given any lattice cocycle, P022 realizes it as the defect of an
affine-equivariant h, whose reduction modulo Λ is an equivariant f. If two
cocycles differ by a coboundary, adjust one lift by a lattice vector; the
adjusted defects then agree. Affine interpolation gives the homotopy.
P023 and smooth covering lifts prove the smooth assertion. ∎

**P025 — Peripheral restriction and affine quotients (FREE).** Fix \(g\in G\) and a **continuous** map \(\eta:\mathbb R\to U\) satisfying \(\eta(s+1)=g\eta(s)\). For a section f as in P024, \(f\circ\eta\) is a continuous translation section for \(R_g\). If b is a continuous lift of f, then \(b\circ\eta\) is a continuous lift of this section and
\[
b(\eta(s+1))-R_gb(\eta(s))=d_g.
\]
Its full class is therefore \([d_g]\in\Lambda/(I-R_g)\Lambda\). In the smooth category require η to be smooth; then the same statement and restriction of homotopies hold smoothly.

\[
 \partial(f\circ\eta)=[d_g]\in\Lambda/(I-R_g)\Lambda.
 \tag{17}
\]

Thus the restriction map on homotopy classes is evaluation at g followed
by coinvariants. If g has finite order m, then
(I+R_g+⋯+R_g^{m−1})d_g=0. These assertions also apply to fibre translations
on an affine torus quotient: if G acts on U×T by
(u,x)↦(gu,R_gx+a_g(u)), then (u,x)↦(u,x+f(u)) commutes with this action and
descends to a homeomorphism, with inverse given by −f.

*Proof.* Substitute η into the lifted cocycle identity to obtain (17).
Changing the lift gives precisely the coboundary ambiguity in that quotient.
Induction on m gives the norm formula for d_{g^m}; d_1=0 proves its vanishing.
For the last assertion both composites have the same affine term a_g(u),
and the remaining equality is exactly f(gu)=R_gf(u). Quotient descent and
inverse descent give the homeomorphism. No extension across a separate cap
follows from this statement. ∎

## The library convention bridge

**P026 — `Basic`: invert the affine monodromy and swap the factors (FREE).**
Write F_c:T→T for x↦Mx+q(c). The existing `MappingTorus.deck f j` is

\[
 (s,x)\longmapsto(s+j,f^{-j}x).
\]

Consequently the base-preserving identification with (1) is

\[
 A_{M,c}\longrightarrow\texttt{MappingTorus.Torus}\,(F_c^{-1}),
 \qquad [x,s]\longmapsto\texttt{mk}\,(F_c^{-1})\,(s,x).
 \tag{18}
\]

*Proof.* The j-th source deck map sends (x,s) to (F_c^jx,s+j); after swapping
factors this is exactly the library deck map with f=F_c^{-1}. Both quotient
maps therefore descend, are inverse, and are continuous by quotient topology.
The base remains [s], so no peripheral orientation is reversed. The affine
inverse is x↦M^{-1}(x−q(c)); merely negating c would be wrong in general. ∎

For c=0, a section from P004 is a `TranslationCocycle` with additive
`monodromy = M⁻¹`: its `shift_add_int` is f(s+j)=M^jf(s), exactly
`(monodromy.toHomeomorph ^ (-j)) (f s)`. The one-step equation implies this
for every integer by induction forward and backward. `TranslationCocycle`
requires additive monodromy and therefore cannot directly take a general
affine F_c^{-1}. First use (10), or the general untwisting in P016, then
transport its shear back. The fibre shift is unchanged by that transport.

**P027 — `SquareZeroWinding`: the nilpotent sign (FREE).** Under N_Λ²=0, let
D be the library's `SquareZeroWinding.Data` with lattice Λ, vector d∈Λ, and

\[
 \texttt{D.nilpotent}=M^{-1}-I=-N_\Lambda.
 \tag{19}
\]

Then `D.monodromy = I + D.nilpotent = M⁻¹`, and its existing polynomial is

\[
 \texttt{D.windingLift}(s)
   =sd-\binom{s}{2}\texttt{D.nilpotent}(d)
   =sd+\binom{s}{2}N_\Lambda d=p_d(s).
 \tag{20}
\]

Its theorem `windingLift_add_int_sub_linearEquiv_neg` becomes exactly (9):
`linearEquiv (-j)` acts by I+jN_Λ=M^j, and the right side is
jd+\(\binom j2\)N_Λd. `D.translationCocycle` and `D.shear ℓ`, transported by
(18) and (10), are therefore H_{q(p_d)} and its ℓ-th power, with full class
ℓ[d]. Using +N_Λ in (19) would model the opposite linear deck convention.
All data fields are satisfied: −N_Λ is continuous and real-linear, its square
is zero, and it preserves Λ. In finite dimension continuity is automatic.

**P028 — Inverse generators and defect signs (FREE).** The subgroup equality

\[
 (I-M^{-1})\Lambda=(I-M)\Lambda
 \tag{21}
\]

gives an identity-on-Λ identification of the two coinvariant groups. If
one actually reverses the positive base parameter, replacing b(s) by b(−s),
its new defect for M^{-1} is −M^{-1}d_b, whose class under (21) is −[d_b].

*Proof.* I−M^{-1}=−M^{-1}(I−M), and M^{-1} preserves both Λ and the image
(I−M)Λ. Also b(−s−1)=M^{-1}b(−s)−M^{-1}d_b. Finally M^{-1} acts trivially on
the quotient, because M^{-1}λ−λ∈(I−M)Λ. Equation (18) does **not** perform
this reversal: it uses inverse library monodromy while retaining positive s.
Thus (18) carries [d] to [d], with no extra minus sign. ∎

**P029 — Existing declarations and exact scope.** The following names were
read at source HEAD `dca41981`; they are existing declarations, not proposed
names for the additional theorems of this text. Paths are relative to the
repository root.

| File / namespace | Existing declaration | What it supplies |
|---|---|---|
| `Lib/Topology/MappingTorus/Basic.lean`, `MappingTorus` | `deck`, `deck_add`, `Torus`, `mk_eq_mk_iff`, `mk_add_one`, `base_mk` | The inverse-power deck quotient and its base |
| `Lib/Topology/MappingTorus/TranslationCocycle.lean`, `MappingTorus.TranslationCocycle` | `cylinder_deck`, `map`, `shear`, `base_shear`, `shear_add_apply` | Equivariant quotient translations, their inverses, and composition |
| same namespace | `zsmul_shift_eq_zero_of_shear_eq` | Equality of actual shear maps detects equality of their torus shifts |
| `Lib/Topology/MappingTorus/SquareZeroWinding.lean`, `MappingTorus.SquareZeroWinding.Data` | `linearEquiv_apply`, `monodromy_zpow`, `windingLift`, `windingLift_add_int_sub_linearEquiv_neg`, `windingShift_add_int`, `translationCocycle`, `shear` | The square-zero formula and every integer deck equation in the library convention |
| same file, `MappingTorus.SquareZeroWinding.Detector` | `functional_windingLift`, `shear_injective` | A primitive character separates actual maps in one integer shear family |

These three modules do not state the full coinvariant/isotopy classification,
the collar extension, or the affine-section theorem proved here. In
particular equality-injectivity of a one-parameter shear family is a different
statement from classification up to isotopy. `SquareZeroWinding.Data` permits
a general ℤ-submodule of a normed real vector space; discreteness and a full
lattice must be supplied to use P003–P010. The generic quotient maps remain
valid without those extra hypotheses. A complete formalization of O1–O4 and
a bundled homeomorphism (18) is additional work; this theory task provides
their proofs and a checked statement-level dictionary.

**P030 — Native sign checks (CHARGED application).** The fixed native basis is
(e_γ,e_u,e_w,e_δ); on its lattice the already defined matrix satisfies

\[
 (M_0-I)(a,b,c,d)=(0,0,b,-a).
\]

Hence its image is ℤe_w⊕ℤe_δ (both inclusions follow from the displayed
formula), and the full defect quotient is ℤ² via [(a,b,c,d)]↦(a,b). The
polynomial p_{ℓe_γ}(s) has coordinates
(ℓs,0,0,−ℓs(s−1)/2). This matches `Center.Native.shearVector` and its proved
`shearVector_succ`; its class is (ℓ,0), and the invariant character γ sees
only the first coordinate. This is a direct application of O1 and O2,
requiring no other K-packet. It does not compute the global gauge image:
that is output N5 of `CENTER_NATIVE_NOETHER_COMPLEMENT` (K4), which can use
O4 and the appropriate native integral cocycle. No part of that output is
assumed here.

In `Center/Native/ToricCap/CollarParam.lean`, `ToricCap.isotopy` is u_{c_0}=−p_{c_0},
and `isotopy_add_one` is the second equation of P015. `affineParam` adds this
negative polynomial to x, exactly the forward map (10). The name `isotopy`
in that file is the polynomial's existing name; it is not a statement that
its scalar multiples are self-maps of the fixed affine mapping torus.
The positive defect and the possibly nonzero real affine shift c_0 are
different data.

**P031 — Attachment direction and category (FREE identity; CHARGED native application).** Retain the forward attachment
convention φ_ℓ=φ_0∘s_ℓ, with s_ℓ acting on the cap boundary coordinates.
The existing `Center.Native.CuspCapData.shearedCollar` in
`Center/Native/ClosedCenterGluing.lean` is instead the **cap leg of a gluing
span**, q↦collar(s_ℓ^{-1}q). These formulas agree: the relation

\[
 \operatorname{cuspEnd}(q)\sim\operatorname{collar}(s_\ell^{-1}q)
\]

becomes, on setting q=s_ℓq′,

\[
 \operatorname{collar}(q′)\sim\operatorname{cuspEnd}(s_\ell q′).
\]

Thus the forward attachment is indeed φ_0∘s_ℓ; its class is +(ℓ,0).
Replacing the inverse in the span without changing its direction would
change the sign. This dictionary retains the native radial collar and does
not alter its smooth structure. O3 makes only the stated collar and exterior
extensions. For the accepted analytic comparison the conclusion remains a
homeomorphism over the base as in C6 P032, not a smooth comparison at the
filled divisor. No analytic comparison or filled-cap theorem is an input to
O1–O5.

## Provenance and completeness

**P032 — Sources and proof boundary.** The source questions were A01 P017
and P022, A02 Lemma 11, and A04 Theorems 4–5, as specified by the algebra
synthesis §6. Those memos are not authorities for any assertion here: the
proofs above establish each output independently, with standard topological
inputs at their natural generality. The main refinements are the explicit
translation-isotopy category, smooth realization for arbitrary M, exact
covariance before cutoff, the closed-end pasting hypothesis, and the sign
(19) forced by the existing Lean definitions. A02's symbol for its lattice
is replaced throughout by Λ, and σ always denotes the full class.

The continuous affine-section proof applies without a free action: finite
stabilizers are handled by affine averaging. The smooth proof constructs
invariant weights on slices, so it does not assume the coarse quotient is
a smooth manifold. The global cocycle classification is proved in P024
rather than assumed from a predecessor. No holomorphic partition of unity,
linear-centralizer extension, native global gauge computation, or classification
of arbitrary boundary diffeomorphisms is claimed. The ordinary mathematical
outputs O1–O5 are complete under their stated structural hypotheses.
