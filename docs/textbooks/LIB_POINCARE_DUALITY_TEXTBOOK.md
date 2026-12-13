# LIB_POINCARE_DUALITY — accepted canonical ordinary mathematical proof

Model: codex (GPT-6). Reasoning effort: xhigh.

2026-10-20. Accepted after independent ordinary mathematical review, verdict
**ACCEPT WITH LISTED CORRECTIONS**, with all eight required corrections incorporated.
Original draft: LIB_POINCARE_DUALITY_TEXTBOOK_DRAFT.md, SHA-256
`96b0356e6440e644f9725b6dcce22ca7d773d064f5ce23d00c224ce77220f25c`.
Independent review: LIB_POINCARE_DUALITY_TEXTBOOK_REVIEW.md, SHA-256
`c0a401a0510b3fbb3f7834d4a0fec5a91109633d27739ce52e815decb2f7c663`.

Corrections incorporated: **1**, named paper sections, four consumers and exact top-homology endpoint; **2**, Euclidean notation and the finite-dimensional smooth model; **3**, the small relative quotient comparison, cap compatibility and the connecting representative inside the intersection; **4**, explicit prism/cone normalization of the identity simplex; **5**, the negative orientation of a point; **6**, the actual two tangent-lattice matrices and their orientation action; **7**, nonnegative degrees, finite free terms, module conventions, total differential and the required truncation; **8**, separate reusable theorems from the particular geometric substitutions.

Rejected corrections: **none**. Paragraph labels P01–P50 are preserved; added arguments have sublabels. The draft's pending-review status is superseded by this acceptance header. This freezes the ordinary mathematics only; no formal elaboration or implementation readiness is asserted. The review's endpoint annotation is stated mathematically below; its exact formal proposition is recorded in section 3 of the companion decomposition.

# Poincaré duality from local singular homology

The identifiers P01, P02, … are the canonical paragraph references. A reference to a paragraph includes its displayed formulas and every qualification. FREE means standard reusable mathematics, including standard results proved here but not yet available in a particular library. CHARGED means a substitution or geometric verification for the particular spaces in the question. Cost of proof does not change that distinction.

This proof serves the paper *S6-three-steps-V8*, §4.2, “The integral transfer page from the local models,” specifically Lemma “Finite cyclic specialization” (label lem:finite-specialization, source lines 1193–1310), and §4.4, “Forward step 3 / backward step 1: exact transfer and S⁶ awareness,” specifically Proposition “Six-dimensional reversible recognition” (label prop:recognition, source lines 1644–1672). The four consumers are: (a) finite-free integral cohomology of a closed integrally orientable four-manifold with free H₁, with the rank formula when it is connected and χ=0; (b) the unimodular cup/evaluation intersection form on H² modulo torsion, and on H² itself under (a); (c) a locally normalized fundamental class and H₆(X;ℤ)≅ℤ for a closed connected simply connected six-manifold; and (d) the orientation-normalized evaluation isomorphism Hⁿ(M;ℤ)≅ℤ for a closed connected integrally oriented n-manifold.

Endpoint annotation for (c): the existing top-homology field, named Center.Native.ClosedCenter.HomologyReceipts.homologySix, asks for the existence of a ℤ-linear isomorphism H₆(X₀;ℤ)≅ℤ for the zero member of the specified closed-center family. The closed-center data provide compactness, Hausdorffness, second countability and a full finite-dimensional real manifold model of dimension six. Simple connectivity supplies connectedness and orientability by P13. The inverse of P42's isomorphism r↦r[X₀] supplies precisely that field. The local characterization of [X₀] is stronger than the field requires. The separate homology_subsingleton field is not supplied by (c); P49 applies only after its stated low-degree vanishings are independently established. The exact source location and formal proposition occur only in the companion decomposition's Lean-readiness section. The particular quotient geometry, H₁ calculations, Euler characteristics, parity information and image-lattice computations remain separate application inputs.

## Conventions and elementary singular theory

**P01 (FREE; scope).** A manifold of dimension n is a Hausdorff, second-countable topological space locally homeomorphic to ℝⁿ, without boundary; n is a nonnegative integer. Closed means compact and without boundary. Connected manifolds are assumed nonempty. Local path connectedness makes connectedness equivalent to path connectedness: path components are open, and the complement of any component is a union of open components. Write ℝⁿ for the Euclidean model and reserve R for the coefficient ring. A smooth manifold modelled on a full n-dimensional real vector space, with the stated Hausdorff and second-countability assumptions, is a manifold in the preceding sense. A commutative coefficient ring R has an identity; when speaking of generators of a rank-one free module we assume R is nonzero. Homology and cohomology are ordinary singular theories. All groups in negative degrees are zero. For A contained in X write

    H_i(X | A; R) = H_i(X, X − A; R),
    H^i(X | A; R) = H^i(X, X − A; R).

This notation denotes support in A, not the homology of A. If A is contained in B, restriction of homology goes from H_i(X | B) to H_i(X | A), while the cohomology map goes from H^i(X | A) to H^i(X | B).

**P02 (FREE; elementary inputs).** We use the following elementary facts in their usual precise forms: subgroups of free abelian groups are free; subgroups of finitely generated abelian groups are finitely generated; a finitely generated torsion-free abelian group is free; a free module has the lifting property against surjections; a finite square integer matrix is invertible over Z exactly when its determinant is ±1. We also use compactness of a finite union, finite subcovers, the Lebesgue-number lemma for a compact metric space, and shrinking a finite open cover of a compact subset of a locally compact Hausdorff space to a finite cover by compact subsets subordinate to the original cover. For the last fact, choose at each point an open neighborhood with compact closure in one of the given opens, take finitely many of the neighborhoods, and intersect their closures with the compact subset. No triangulation theorem, manifold classification, characteristic class, or duality theorem is an input.

**P03 (FREE; chains, cochains, and evaluation).** Let Δ^j be the convex hull of the ordered vertices v_0,…,v_j. The module C_j(X;R) is free on the continuous maps σ:Δ^j→X; chains have finite support. Put ∂σ=Σ_i(−1)^i σ[v_0,…,v̂_i,…,v_j]. Deleting two distinct vertices in either order gives opposite signs, so ∂²=0. The chains of a subspace are identified with the submodule on simplices whose images lie there. Set C_*(X,A;R)=C_*(X;R)/C_*(A;R). Its differential is well defined since faces remain in A. Put C^j(X,A;R)=Hom_R(C_j(X,A;R),R), with δφ=φ∂. Equivalently these are cochains on X vanishing on all simplices in A. Cocycles modulo coboundaries define H^j. Evaluation of a cocycle on a cycle descends to a pairing: φ(∂b)=δφ(b)=0 and δψ(z)=ψ(∂z)=0. A continuous map of pairs induces maps by composition of simplices and precomposition of cochains; these commute with differentials and evaluation. These conventions also identify C^*(X,A;R) with Hom_Z(C_*(X,A;Z),R).

**P04 (FREE; exact sequences and homotopy).** A short exact sequence of chain complexes gives a long exact homology sequence. Explicitly, lift a quotient cycle z to b in the middle complex. Its boundary is the image of a unique element a in the left complex; ∂a=0 by injectivity, and the connecting map is [z]↦[a]. Changing the lift adds a boundary in the left complex, and changing z by a boundary does the same. At the quotient term, zero connecting class permits subtracting an element from b to make it a cycle; at the left term, a cycle becoming a boundary is the boundary of a lift of a quotient cycle; at the middle term, a cycle projecting to a boundary can be changed by a boundary into a left cycle. These three statements prove exactness everywhere. The cochain construction is the same with degrees increasing. For pairs, the sequence 0→C(A)→C(X)→C(X,A)→0 splits in each degree on simplex bases, so applying Hom gives the cohomology sequence as well. For a homotopy F:X×[0,1]→Y, triangulate Δ^j×[0,1] by the j+1 simplices with vertices (v_0,0),…,(v_i,0),(v_i,1),…,(v_j,1), with coefficients (−1)^i. Interior faces cancel and the top, bottom, and side faces give ∂P+P∂=F_{1*}−F_{0*} with these coefficients. Thus homotopic maps induce the same maps, also on pairs if the homotopy preserves the subspace. A point has H_0=R and all higher homology zero by the alternating boundary of its single simplex in each degree; its cohomology has the same description. Contractible spaces consequently have these groups.

**P05 (FREE; subdivision and small chains).** Given an open cover U of X, let C^U(X;R) be generated by simplices lying in one member. Its inclusion is a chain-homotopy equivalence, with homotopies preserving the image of each simplex. Here are the details needed later. On affine simplices, define subdivision recursively by coning the subdivided boundary to the barycenter. The cone identity ∂(b*c)=c−b*∂c, using augmentation in degree zero, proves that subdivision S commutes with ∂. Construct T inductively by coning the cycle τ−Sτ−T∂τ inside the affine simplex τ; in degree zero it is zero. The cycle assertion follows from the already proved identities on faces. Hence id−S=∂T+T∂. Realizing these affine chains in each singular simplex gives operators on singular chains with the same identities, all carried by that simplex's image. For a j-simplex, barycenters of nested nonempty faces F⊂G differ by at most (1−|F|/|G|) times its diameter, hence by at most j/(j+1) times the diameter. The vertices of every subdivided simplex are such barycenters. Repetition therefore makes mesh tend to zero. Applying the Lebesgue-number lemma to the inverse-image cover of each compact Δ^j proves that a sufficiently large iterate of every finite chain is U-small. The iterated homotopy T_N=Σ_{a=0}^{N−1}TS^a satisfies id−S^N=∂T_N+T_N∂ and preserves small chains.

For completeness one obtains an actual retraction, not just isomorphisms on homology. Induct on the dimension of a basis simplex σ, having defined a small-chain map ρ and a homotopy H on its faces with id−ρ=∂H+H∂. Let a=σ−H∂σ, so ∂a=ρ∂σ. Choose N with S^N a small and put

    ρσ = S^N a + T_N ρ∂σ,       Hσ = T_N a.

The second summand is small because ρ∂σ is small. The displayed identities give ∂ρσ=ρ∂σ and σ−ρσ=∂Hσ+H∂σ. For a simplex already small choose ρσ=σ and Hσ=0; its faces have already received that choice. Extend linearly. Every term is carried by the original simplex, so the construction restricts to every subspace. This last property supplies relative chain-homotopy equivalences and, on dualizing, cochain-homotopy equivalences for every coefficient ring. The small-chain assertion is the statement of Hatcher, Proposition 2.21; the proof just given records the support property needed here. [Hatcher, Chapter 2](https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf).

**P06 (FREE; excision in the required form).** If Z⊂A⊂X and closure(Z)⊂interior(A), then inclusion (X−Z,A−Z)→(X,A) induces isomorphisms on homology and cohomology, naturally in maps of such diagrams. Indeed interior(A) and X−closure(Z) cover X. Subdivision therefore gives a chain-homotopy equivalence from C(A)+C(X−Z) to C(X); the construction in P05 may fix every simplex already in this sum and preserves C(A). Quotienting by C(A) gives the chain-homotopy equivalence

    C(X−Z)/C(A−Z) → C(X)/C(A),

since the intersection of the two simplex-generated submodules C(A) and C(X−Z) is C(A−Z). Dualization proves the cohomology assertion without assuming that Hom preserves arbitrary quasi-isomorphisms. Naturality concerns the induced inclusion maps, not the choices of the retraction. In particular, for a closed K⊂X and an open W containing K, (W,W−K)→(X,X−K) induces isomorphisms: take Z=X−W, whose closure is itself and lies in the open set X−K. We will use this for K={x}, for compact K, and for a finite union or intersection of compact sets. This is excision, Hatcher Theorem 2.20, with its cohomological consequence proved by the same chain equivalence. [Hatcher, Chapter 2](https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf).

**P07 (FREE; the two Mayer–Vietoris sequences).** If X=U∪V with U,V open, the sequence

    0 → C(U∩V) → C(U)⊕C(V) → C(U)+C(V) → 0

has maps a↦(a,a), (b,c)↦b−c. Exactness follows by comparing coefficients of each singular simplex. P05 identifies the last complex with C(X) up to homotopy. Thus ordinary homology has the Mayer–Vietoris sequence, with connecting map [z]↦[∂z_U] when a small cycle is written z=z_U+z_V. For compact K,L in a Hausdorff X, put A=X−K and B=X−L. There is also the degreewise split exact sequence

    0 → C(X)/C(A∩B) → C(X)/C(A) ⊕ C(X)/C(B)
      → C(X)/(C(A)+C(B)) → 0,

with diagonal and difference maps. Exactness again holds on the simplex basis. The inclusion C(A)+C(B)→C(A∪B) is a chain-homotopy equivalence by P05 applied in A∪B, and induces the required quotient comparison by P04; P07a gives both its homological and cohomological justification explicitly. Consequently

    … → H_{i+1}(X | K∩L) → H_i(X | K∪L)
      → H_i(X | K)⊕H_i(X | L) → H_i(X | K∩L) → … .

Dually, the exact cochain sequence has first term the cochains vanishing on C(A)+C(B), middle terms C^*(X,A)⊕C^*(X,B), last term C^*(X,A∩B), and maps diagonal and difference. Surjectivity of the last map is literal: for φ vanishing on C(A∩B), assign φ_A(σ)=0 on simplices in A and φ_A(σ)=φ(σ) on all other simplices, and put φ_B=φ_A−φ. Then φ_B vanishes on B. Its long exact sequence, with the quotient comparison of P07a at the first term, is

    … → H^q(X | K∩L) → H^q(X | K)⊕H^q(X | L)
      → H^q(X | K∪L) → H^{q+1}(X | K∩L) → … .

If δφ=0 and φ=φ_A−φ_B, its connecting map is represented by δφ_A=δφ_B. This explicit representative will fix the duality sign.

**P07a (FREE; comparison of the small relative quotient).** In P07 put S=C(A)+C(B), T=C(A∪B), Q=C(X)/S and Q′=C(X)/T. The quotient map π:Q→Q′ induces isomorphisms on homology and, contravariantly, on cohomology. Indeed P05, applied to the open cover A,B of A∪B, gives a retraction T→S with homotopy zero on S. On T/S the identity is therefore homotopic to zero. The exact sequence

    0 → T/S → Q → Q′ → 0

splits in every degree on simplex bases: S and T are spans of nested subsets of the singular-simplex basis. Its homology sequence gives the homology isomorphism. Dualizing preserves exactness because of this degreewise splitting, and a contraction dualizes to a contraction, so the cohomology sequence gives the cohomology isomorphism for every coefficient ring. This does not infer a dual quasi-isomorphism from an arbitrary quasi-isomorphism. P22a will prove compatibility with cap after cap has been defined. The comparison applies equally inside any open subspace, with A and B intersected with that subspace.

**P08 (FREE; integral universal coefficients).** For any chain complex C of free abelian groups and any abelian group G, evaluation fits into a natural exact sequence

    0 → Ext¹_Z(H_{q−1}(C),G) → H^q(Hom_Z(C,G))
      → Hom_Z(H_q(C),G) → 0.

Set Z_j=ker∂_j and B_j=im∂_{j+1}. They are free. The sequence 0→Z_j→C_j→B_{j−1}→0 splits since B_{j−1} is free. A homomorphism H_q→G extends from Z_q to C_q using this splitting and is a cocycle, proving evaluation is onto. A cocycle in its kernel vanishes on Z_q, so it is ψ∂_q for a unique ψ:B_{q−1}→G. It is a coboundary exactly when ψ extends to C_{q−1}, equivalently to Z_{q−1}, because Z_{q−1} is a direct summand of C_{q−1}. Thus the kernel is

    coker[Hom(Z_{q−1},G) → Hom(B_{q−1},G)],

which is Ext¹ computed by the free resolution 0→B_{q−1}→Z_{q−1}→H_{q−1}→0. This also proves naturality of the injection and evaluation; no natural splitting is asserted. If H_{q−1} is free, that resolution splits and the kernel is zero. For Z/m the resolution Z --m→ Z gives Ext¹(Z/m,Z)=Z/m; for a finitely generated group, decomposing into a finite direct sum gives that its Ext with Z is precisely a group isomorphic to its torsion subgroup. This is Hatcher Theorem 3.2. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

## Local homology and the orientation covering

**P09 (FREE; spheres and local groups).** Reduced homology of S^d with coefficients R is R in degree d and zero otherwise. For d=0 this is the kernel of augmentation R⊕R→R. Cover S^d, d>0, by the complements of its north and south poles; each is contractible and their intersection retracts radially onto S^{d−1}. The reduced version of P07 gives the suspension isomorphism in all degrees and proves the assertion by induction. For n>0, ℝⁿ−{0} retracts onto S^{n−1} by x↦x/||x|| and the homotopy changing the radial coordinate linearly to 1. The pair sequence and contractibility of ℝⁿ now give

    H_i(ℝⁿ,ℝⁿ−{0};R) = R if i=n, and 0 otherwise.

For n=1 the reduced H_0 of the two components is essential. For n=0 the pair is (point,empty), with H_0=R. Excision and a chart give the same result for H_i(M,M−{x};R) at every point of an n-manifold. There is no preferred isomorphism with R until an orientation is chosen.

**P10 (FREE; convex compact supports).** If C⊂ℝⁿ is nonempty, compact and convex and x∈C, the map

    H_i(ℝⁿ | C;R) → H_i(ℝⁿ | {x};R)

is an isomorphism in all degrees. For n>0 choose radius r with C inside the open radius-r ball centered at x. Both complements retract onto the same radius-r sphere by

    y ↦ x + ((1−t)+t r/||y−x||)(y−x).

For y outside C the segment of this radial ray between y and radius r stays outside C: if an outward point were in C, convexity together with x∈C would put y in C; inward points of radius at least r are outside by the choice of r. This proves the needed homotopy without assuming that x is an interior point of C or that a radial boundary function is continuous. The inclusion of complements commutes with these retractions. The pair sequences of the contractible ambient ℝⁿ therefore give the assertion, including degree zero by reduced homology. For n=0 it is the identity. Empty supports give zero groups. Excision transports the result to compact convex sets in a chart identified with all of ℝⁿ.

**P11 (FREE; topology of local homology).** Define the local-homology space E_R(M) as the disjoint union of the modules H_n(M | {x};R), with projection to M. A chart identified with ℝⁿ, a compact closed coordinate ball D, and a class a∈H_n(M | D;R) give a section over interior(D) by x↦a_x. Declare these local sections open sheets. They form a basis: at a common point choose a smaller closed coordinate ball inside both interiors. The two classes restrict to its support group; by P10 evaluation at that point is injective, so equal values imply agreement throughout the smaller ball. This also shows that sheet changes in coordinates R×interior(D) are locally constant R-linear automorphisms. Every local group is reached, by P10, by exactly one a. Hence E_R(M)→M is a covering with discrete fibre the additive set R, locally a bundle of R-modules. To see explicitly that its restriction to a coordinate copy of ℝⁿ is trivial, fix a local generator at the origin. For any compact coordinate ball D, choose a larger convex ball containing both D and the origin and restrict the unique class having that generator at the origin. Two larger balls give the same answer by comparison in a third larger ball and P10. The resulting compatible generators trivialize all the local groups on the coordinate copy.

For integral coefficients let Or(M)⊂E_Z(M) consist of the two generators in each fibre. It is a two-sheeted covering, the orientation covering. For general R, the integral local generator gives, by the sphere calculation, the generator after coefficient change; a change of integral generator changes its sign. Thus the transition functions of E_R(M) are multiplication by ±1. This conclusion does not require a choice of a global orientation.

**P12 (FREE; definition and transport of orientation).** An R-orientation is a continuous section o of E_R(M) whose value at every point generates the local rank-one free R-module. In coordinates its coefficient is a unit of R. An integral orientation is exactly a section of Or(M). Restricting to open subsets preserves orientation. A section of E_R(M) is determined by its value at one point on a connected M: lift a path through the covering, subdividing its compact parameter interval into finitely many intervals in trivializing opens; the starting value forces its value on each successive interval. In particular, for an oriented connected M every section is uniquely r o for a single r∈R. Integral orientability implies R-orientability by coefficient change. These definitions are local-homological, so no tangent-bundle comparison is being used.

**P13 (FREE; simply connected implies orientable).** Suppose M is connected and simply connected, and fix x_0 and one generator u_0∈H_n(M | {x_0};Z). For x choose a path from x_0 to x and lift it to Or(M), starting at u_0; define o_x as the endpoint. Path lifts exist and are unique by the interval subdivision argument in P12. Homotopic paths with fixed endpoints have lifts with the same endpoint: subdivide the homotopy square into a rectangular grid subordinate to finitely many inverse images of trivializing neighborhoods, and propagate the chosen sheet across the rectangles. Uniqueness on a common edge makes these local lifts agree. The lift above a fixed endpoint is a continuous path in a discrete fibre and is constant. Since any two such paths in M are homotopic relative endpoints, o_x is independent of the path. In a small ball about x, append paths inside that ball; all endpoints lie on one sheet. Thus x↦o_x is continuous. It is the unique orientation with o_{x_0}=u_0. Replacing u_0 by −u_0 reverses it. This proves existence without asserting a canonical sign and without proving the classification of all coverings.

## The compact local-to-global lemma and the fundamental class

**P14 (FREE; exact statement).** Let M be an n-manifold, K⊂M compact, and s a continuous section of E_R(M). There is a unique class s_K∈H_n(M | K;R) with (s_K)_x=s_x for all x∈K. Moreover H_i(M | K;R)=0 for i>n. The uniqueness assertion includes the following stronger formulation: any class in H_n(M | K;R) whose restriction is zero at every point of K is zero. We prove the stronger assertion simultaneously. For K empty, all three assertions hold because the relative complex is zero. This is exactly the local-to-global assertion needed from Hatcher Lemma 3.27, including its higher-degree vanishing. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

**P15 (FREE; finite unions).** Suppose P14 holds for K,L,K∩L. The support Mayer–Vietoris sequence in P07 starts, in the relevant range, as

    0 → H_n(M | K∪L) → H_n(M | K)⊕H_n(M | L)
      → H_n(M | K∩L).

The zero on the left is justified by H_{n+1}(M | K∩L)=0. The classes s_K and s_L have equal restrictions on K∩L by uniqueness there. Exactness therefore supplies a class on K∪L restricting to both. Any class locally zero on K∪L restricts to zero on K and L, and is zero by injectivity of the diagonal map. For i>n, the support sequence places H_i(M | K∪L) between the zero groups H_{i+1}(M | K∩L) and H_i(M | K)⊕H_i(M | L). This proves all the assertions for the union.

**P16 (FREE; finite convex unions in one chart).** For a nonempty compact convex set in a chart identified with ℝⁿ, P10 proves higher vanishing and injectivity of local restriction. The restriction of s to that chart has constant coefficient in a coordinate generator: the chart is connected and the sheet coordinates in P11 trivialize E_R there. The corresponding scalar multiple of the convex-support generator supplies s_K. Hence P14 holds for one compact convex set. It holds for any finite union of such sets by induction on their number: the intersection of the last set with the previous union is a union of at most one fewer compact convex sets. The same induction therefore applies to this intersection before P15 is used. Empty intersections cause no exception.

**P17 (FREE; arbitrary compact sets in one chart).** Let K⊂ℝⁿ be compact, using excision to work in this chart. A relative class a∈H_i(ℝⁿ | K;R) has a finite representative z whose boundary is a chain in ℝⁿ−K. Let F be the union of the images of the simplices appearing in ∂z. If F is nonempty its distance from K is positive; if F is empty impose no distance restriction. Cover K by finitely many closed balls D_j centered at points x_j∈K, with positive radii small enough that their union L avoids F. The same chain z is a relative cycle for L, giving a_L mapping to a. If i>n, P16 gives a_L=0. If i=n and a restricts to zero at every point of K, then a_L restricted to D_j has zero value at x_j, and is zero by P10. Its values at all points of D_j are therefore zero. P16 applied to L now gives a_L=0, hence a=0. This proves vanishing and injectivity for K. For existence choose one large closed ball D containing K. The section s has constant coefficient in the chart; the corresponding class on D restricts to the required class on K. Notice that only the boundary support F has to miss L; the support of z itself need not miss K or L.

**P18 (FREE; completion on a manifold).** Cover K by finitely many compact sets K_1,…,K_r, each contained in a coordinate open homeomorphic to ℝⁿ, using P02. Induct on r. The previous union and K_r have P14; their intersection is a union of at most r−1 compact sets K_j∩K_r, each still contained in a chart. The inductive assertion is for every such family of at most r−1 sets, so it applies to the intersection. P15 finishes the induction. This proves P14 without replacing an arbitrary compact set by a polyhedron and without a circular assertion about intersections of charts.

**P19 (FREE; fundamental class and top homology).** Let M be closed and R-oriented by o. Taking K=M gives a unique class [M]_o∈H_n(M;R) restricting to o_x at every x. It is the fundamental class for that orientation. Every absolute n-cycle defines a continuous section of E_R(M): its restrictions near x factor through H_n(M | D;R) for a small coordinate ball D, so they have precisely the local description in P11. Thus P14 with K=M identifies H_n(M;R) with the module of sections of E_R(M). If M is connected, P12 identifies this module with R by s=r o↦r. Consequently

    R → H_n(M;R),  r ↦ r[M]_o

is an isomorphism, and for every x the restriction H_n(M;R)→H_n(M | {x};R) is an isomorphism sending [M]_o to o_x. Also H_i(M;R)=0 for i>n by P14. Existence, uniqueness, and the restriction isomorphism precede cap product. For a disconnected closed oriented manifold there are finitely many components (they form an open cover), and top homology is one copy of R for each component. This is the oriented part of Hatcher Theorem 3.26. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

**P20 (FREE; compatibility of compact fundamental classes).** On an oriented M, not necessarily compact, write μ_K=o_K for compact K. If K⊂L, restriction sends μ_L to μ_K by uniqueness. If W is an open neighborhood of K, excision sends μ_K computed in W to μ_K computed in M because it preserves every local restriction. These are equalities of the natural maps, not choices of unrelated generators. They are the compatibility statements needed to define a single duality map on compact supports.

## Cap and cup products

**P21 (FREE; the chain cap product).** For φ∈C^p(X;R), p≥0, and an m-simplex σ with m≥p, define

    σ ⌢ φ = φ(σ[v_0,…,v_p]) σ[v_p,…,v_m] ∈ C_{m−p}(X;R),

and extend R-bilinearly. Set it to zero for m<p. The convention evaluates the front face and retains the back face. Its boundary identity is

    ∂(c ⌢ φ) = (−1)^p(∂c ⌢ φ − c ⌢ δφ).                 (1)

To verify it for m>p, expand the right side. In ∂σ⌢φ the deleted vertices of indices i≤p produce evaluations on the (p+1)-front face with one vertex deleted; these cancel the corresponding terms of σ⌢δφ. The remaining term of δφ deletes vertex p+1 and has coefficient (−1)^{p+1}; after the subtraction and the outside factor (−1)^p it gives the zeroth face of the back simplex, with coefficient +1. The deletions of indices i>p in ∂σ retain the same front evaluation and have coefficient (−1)^{p+i}=(−1)^{i−p}; these are the remaining faces of the back simplex. For m=p both sides are zero, and for m<p the same convention makes both sides zero. This proves (1) including the degree endpoints.

**P22 (FREE; descent and the relative cap product actually used).** Formula (1) gives H_m(X;R)×H^p(X;R)→H_{m−p}(X;R). More particularly, it gives

    H_m(X,A;R) × H^p(X,A;R) → H_{m−p}(X;R).             (2)

Here ∂c lies in C(A) and δφ=0, so ∂(c⌢φ)=0 because every front face of a simplex in A lies in A and φ vanishes there. Replacing c by c+a with a∈C_m(A) makes no change. Replacing c by c+∂b changes the cap by (−1)^p∂(b⌢φ). Replacing φ by φ+δψ, where ψ vanishes on A, changes it by (−1)^p∂(c⌢ψ). This proves well-definedness in both variables; bilinearity follows from the defining formula. No assertion about an arbitrary triple of subspaces is needed to obtain (2). In particular (2) applies with A=M−K.

**P22a (FREE; cap for the small relative quotient and its comparison).** More generally let S be a chain subcomplex spanned by a collection of singular simplices containing every face of each of its simplices. The proof of P22 applies to C(X)/S and its dual. If ∂c∈S and a cocycle ψ vanishes on S, then ∂c⌢ψ=0 because ψ vanishes on all the front faces, and (1) makes c⌢ψ an absolute cycle. Adding an element of S to c changes the cap by zero. Adding a relative boundary changes it by an absolute boundary; changing ψ by a coboundary in the dual of C(X)/S does the same, by the identities in P22. These statements prove a well-defined pairing

    H_m(C(X)/S) × H^p(Hom_R(C(X)/S,R)) → H_{m−p}(X;R).

In particular S=C(A)+C(B) has the required face property. With Q,Q′ and π as in P07a, every ordinary relative class β on Q′ satisfies

    [c] ⌢ π^*β = (π_*[c]) ⌢ β.

To prove this equality, represent β by a cocycle vanishing on T=C(A∪B). Both sides are represented by the identical chain c⌢β. Since π^* is an isomorphism by P07a, every cohomology class on Q is π^*β for exactly one ordinary relative class β. Thus this equality identifies all caps in the small relative model with the ordinary relative cap. No claim is made that an individual small relative cocycle already vanishes on every simplex of A∪B.

**P23 (FREE; naturality and support).** For a continuous f:X→Y, direct substitution on every simplex gives

    f_*(c ⌢ f^*φ) = f_*c ⌢ φ.                          (3)

The same identity holds for maps of pairs for which (2) is defined. A cap of a chain supported in an open W is supported in W because the retained face remains there. If K⊂L and φ vanishes on X−K, the cap with a representative of μ_L equals the cap with its image in H_n(X | K); this follows from P22 and the literal identity on representatives. In conjunction with P20 it makes the maps α↦μ_K⌢α compatible as K increases. Naturality under excision is (3) applied to the inclusion, with the excision isomorphisms of P06.

**P24 (FREE; cup product and its relation to cap).** For φ∈C^p(X;R), ψ∈C^q(X;R), define

    (φ∪ψ)(σ) = φ(σ[v_0,…,v_p]) ψ(σ[v_p,…,v_{p+q}]).

Expansion of δ gives δ(φ∪ψ)=δφ∪ψ+(−1)^pφ∪δψ: deletions strictly before the cut occur in the first summand, deletions after it in the second, and the two extra terms at the cut have opposite signs and cancel. Thus cup descends to cohomology. Repeatedly cutting an ordered simplex gives associativity and, already on chains,

    (c⌢φ)⌢ψ = c⌢(φ∪ψ),
    ⟨φ∪ψ,c⟩ = ⟨ψ,c⌢φ⟩       when deg(c)=p+q.          (4)

The constant 0-cochain 1 is a two-sided unit and c⌢1=c. All these operations commute with pullback by the same front-face formulas. Evaluation in (4) is the actual Kronecker evaluation of P03 and P08.

**P25 (FREE; graded commutativity, with its chain justification).** The Alexander–Whitney diagonal is

    AW(σ)=Σ_{r=0}^m σ[v_0,…,v_r] ⊗ σ[v_r,…,v_m]

in C_*(X;R)⊗_R C_*(X;R), whose differential is ∂(a⊗b)=∂a⊗b+(−1)^{deg a}a⊗∂b. It is a chain map. In the expanded boundary, a deletion before a cut is the left-factor differential, a deletion after a cut the right-factor differential; the terms which delete a cutting endpoint cancel between adjacent cuts. The remaining terms are exactly AW(∂σ). The graded flip τ(a⊗b)=(−1)^{deg a deg b}b⊗a is also a chain map.

Here is a homotopy between AW and τAW, so no commutativity theorem is being assumed. The augmented singular complex of Δ^m contracts to a vertex by coning; denote the contraction by h, so ∂h+h∂=id−ηε. Its tensor square contracts to R by h⊗id+(ηε)⊗h (with the tensor sign convention); the second summand is nonzero only when the first factor has degree zero. Induct on m to construct a natural homotopy K on a singular m-simplex. On the identity simplex of Δ^m, the chain

    w=(τAW−AW)(id_Δ)−K(∂id_Δ)

is a cycle: apply ∂, use the two chain-map identities and the inductively constructed homotopy on faces. In degree zero its augmentation is zero. The tensor contraction supplies a chain with boundary w. Choose that chain as K(id_Δ), and for an arbitrary σ push it forward by σ on both tensor factors. This is natural and yields ∂K+K∂=τAW−AW. For cocycles φ,ψ, evaluation of φ⊗ψ on this identity says that

    (−1)^{pq}ψ∪φ − φ∪ψ

is a coboundary, namely the coboundary of its evaluation on K. Hence α∪β=(−1)^{pq}β∪α in cohomology. The assertion is Hatcher Theorem 3.11; the construction above proves the part needed here and does not require a general cross-product equivalence. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

## Compact supports and the duality isomorphism

**P26 (FREE; compactly supported cohomology).** Define

    H_c^q(M;R) = colim_{K⊂M compact} H^q(M | K;R),

using the maps of P01. Concretely, an element is represented at one compact support; two representatives are equal if they become equal at some common larger compact support. Finite unions make this a filtered system. For an open inclusion j:W→M, excision identifies H^q(W | K) with H^q(M | K) for every compact K⊂W, giving the covariant extension map j_!:H_c^q(W)→H_c^q(M). It is not ordinary contravariant restriction. If M is compact the final support K=M gives H_c^q(M)=H^q(M).

**P27 (FREE; continuity and exactness).** Filtered direct limits of exact sequences of modules are exact: if a representative becomes zero after the next map in the limit, it becomes zero at some later index; exactness there supplies a preimage, which represents a preimage in the limit. Conversely composites are zero at every index. If M is an increasing union of open W_i, every compact subset lies in some W_i: choose a finite subcover by the W_i and take the largest index. Consequently colim_i H_c^q(W_i)=H_c^q(M). Also colim_i H_j(W_i)=H_j(M): a singular cycle uses finitely many compact simplex images, so is contained in one W_i; a finite bounding chain showing it is zero is contained in a later W_i. This proves surjectivity and injectivity. The same reasoning works for filtered increasing open unions, but a sequence suffices below.

**P28 (FREE; compact-support Mayer–Vietoris).** For M=U∪V, take the cohomological support sequence of P07 over all compact K⊂U and L⊂V and pass to its filtered limit. Excision identifies the single-support terms with those in U,V, and the intersection-support term with that in U∩V. The sets K∪L are cofinal among compact subsets of M: shrink the two-open cover of a compact set to compact subsets in U and V as in P02. The sets K∩L are cofinal among compact subsets of U∩V because one can take K=L equal to that compact set. The pairs (K,L) with K,L both containing a given compact subset of U∩V form a directed nonempty set; likewise enlargement by a fixed K or L handles the other terms. Thus no inverse-limit assertion is hidden here. P27 supplies exactness of

    … → H_c^q(U∩V) → H_c^q(U)⊕H_c^q(V)
      → H_c^q(M) --δ→ H_c^{q+1}(U∩V) → …,

where the first map is the two extensions and the second is their difference.

**P29 (FREE; definition of duality).** For an oriented n-manifold M, P20, P22 and P23 give a well-defined linear map

    D_M:H_c^q(M;R) → H_{n−q}(M;R),
    D_M([α at K]) = μ_K ⌢ α.                          (5)

For an open W⊂M with the restricted orientation, (3) and excision give D_M j_!=j_*D_W. For q<0 both the cohomology group and its map are zero by convention. For q>n the target and map are zero. The assertion that these maps are isomorphisms in all degrees will prove both the stated duality and all needed vanishings.

**P30 (FREE; the connecting-map calculation).** In the compact-support sequence for M=U∪V, the ordinary homology sequence from P07 has matching terms in degrees n−q. The squares not involving connecting maps commute by P29. With the signs fixed in P07, the remaining square is

    ∂_MV D_M = (−1)^{q+1} D_{U∩V} δ.                 (6)

We prove this rather than treating it as automatic naturality. At finite supports K⊂U, L⊂V put A=M−K, B=M−L. Represent α∈H^q(M | K∪L) by φ vanishing on C(A∩B). Write φ=φ_A−φ_B as in P07, with δφ_A=δφ_B. Subdivide a representative c of μ_{K∪L} until it is small for the three-open cover

    U−L,       U∩V,       V−K.

These do cover M: a point outside the middle open lies in exactly one of U,V and cannot belong to the compact set assigned to the other. Write c=a+b+d, with the three corresponding supports. Then b represents μ_{K∩L} in U∩V, and a+b represents μ_K in U. To check the latter assertions at the chain level, use ∂c∈C(M−(K∪L)), and observe that d and ∂d avoid K, while a,d and their boundaries avoid K∩L. Thus ∂(a+b)∈C(U−K) and ∂b∈C((U∩V)−(K∩L)); local restrictions give the designated classes by P14.

**P30a (FREE; the connecting representative in the intersection).** Put Y=U∩V. In the preceding decomposition c=a+b+d, the equality ∂b=∂c−∂a−∂d shows more than membership in C(M−(K∩L)): it shows ∂b∈C(A)+C(B), because ∂c∈C(A∩B), ∂a∈C(B), and ∂d∈C(A). Since ∂b is supported in Y, comparison of coefficients in the simplex basis puts it in C(A∩Y)+C(B∩Y). Apply P07a and P22a inside Y. The class of b in this small relative quotient maps to μ_{K∩L}, by the local restrictions already checked in P30. The restriction of δφ_A represents the cohomological connecting class in the small relative model; its image under the inverse cohomology comparison is the ordinary relative connecting class. Consequently b⌢δφ_A represents D_Yδ[φ] in H_{n−q−1}(Y). This identifies the first route through the diagram before its sign is calculated.

**P30b (FREE; the signed boundary identity).** The route using δ then D is represented by b⌢δφ_A. By (1), it is homologous, in U∩V, to ∂b⌢φ_A. The route using D then the homology connecting map uses

    c⌢φ = a⌢φ + (b⌢φ+d⌢φ),

a sum of chains in U and V, and is represented by ∂(a⌢φ). The following are equalities of chains:

    ∂(a⌢φ) = (−1)^q ∂a⌢φ
             = (−1)^q ∂a⌢φ_A
             = (−1)^{q+1} ∂b⌢φ_A.

The first equality uses δφ=0. The second uses a⊂U−L⊂B, so φ_B vanishes on its faces. The last uses ∂(a+b)∈C(U−K)⊂C(A), so its cap with φ_A is zero. Both the final chain and the bounding chain b⌢φ_A lie in U∩V. This proves (6), including the location of the homology witnessing the equality. It passes to compact supports by P27. This is the technical content of Hatcher Lemma 3.36 with an explicit choice of sign convention. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

**P31 (FREE; the finite-union implication).** If D_U,D_V,D_{U∩V} are isomorphisms in every degree, so is D_M. Use the five consecutive terms centered on H_c^q(M) in P28 and the matching ordinary homology terms. Equation (6) is harmless: multiplying the vertical maps in the five-term diagram by suitable signs makes all four squares commute. Here is the exact diagram argument. For surjectivity, take a middle element in the lower row, lift its image in the fourth term by that term's vertical isomorphism; its next image is zero by injectivity at the fifth term, so lift it from the third term in the upper row. Subtract the image of this lift from the original lower element; the difference lies in the image of the second lower term, which lifts through its vertical isomorphism. Correct the chosen upper middle element by that lift. For injectivity, an upper middle element mapping to zero has zero image in the fourth upper term by injectivity there. Lift it from the second upper term. Its lower image lies in the image of the first lower term, which lifts through the first vertical isomorphism. Subtract that first-term image from the second-term lift; injectivity of the second vertical map makes the result zero, and hence the original middle element is zero. This proves the required five-lemma instance directly.

**P32 (FREE; the increasing-union implication).** If M=⋃_i W_i with W_i open increasing and every D_{W_i} an isomorphism, P23 and P27 identify D_M with their direct limit. The inverses are compatible because the maps commute with the D's and the D's are bijective. They therefore induce an inverse to D_M. This proves the implication without any assumption about an increasing union of closed sets.

**P33 (FREE; the Euclidean calculation).** For M=ℝⁿ choose cofinally the closed concentric balls K. Choose a larger closed ball D, identified with Δ^n by a homeomorphism. Excision and radial pair homotopies identify H^q(ℝⁿ | K) with H^q(D,∂D) and H_n(ℝⁿ | K) with H_n(D,∂D). More explicitly, use the open interior of D in excision; its inclusion into D is a pair homotopy equivalence for complements of the smaller ball, by moving only the outer collar inward. Then D−K retracts outward to ∂D, so its inclusion gives the same relative groups by the pair sequences. These identifications agree with inclusions into the ambient contractible ℝⁿ and with cap by P23.

**P33a (FREE; the simplex generator with multiplicity one).** The identity simplex e is a generator of H_n(Δ^n,∂Δ^n;Z). One elementary check fixes the possible multiplicity: its boundary is the alternating sum of the facets. For n≥2 let F be the facet opposite v_0, and write t_0 for the barycentric coordinate of v_0. In the boundary sphere use the opens U={t_0<2/3} and V={t_0>1/3}. The first retracts onto F by reducing t_0 to zero and renormalizing the other coordinates; the second contracts to v_0 by increasing t_0 to one. Their intersection is ∂F×(1/3,2/3), by the same renormalization. For n≥2 let f be the identity (n−1)-simplex of F and z=∂f. Write C for coning to v_0, so e=Cf and ∂e=f−Cz. Put h(y)=(v_0+y)/2 on ∂F. The prism operator for the homotopy y↦(1−t/2)y+(t/2)v_0 gives p=Pz, with ∂p=h_*z−z. The chain u=f+p lies in U and satisfies ∂u=h_*z. The chain v=−C(h_*z) lies in V and satisfies ∂v=−h_*z. Further,

    (u+v)−∂e = p−C(h_*z)+Cz = p−C∂p = ∂(Cp).

All these comparison chains lie in ∂Δ^n: every simplex of z omits a vertex of F, and its prism and cone still omit that vertex. Thus u+v represents [∂e], and the Mayer–Vietoris connecting map sends it to [h_*z]. Projection U∩V→∂F sends h_*z to z. The pair connecting map for (F,∂F), and induction on n, identify [z] as a generator. Hence [∂e], and then [e] under the pair connecting isomorphism for (Δ^n,∂Δ^n), are generators. For n=1 use reduced homology: ∂e=[v_1]−[v_0] generates the kernel of augmentation on the two endpoints, and the relative connecting isomorphism identifies [e] as a generator. At n=0 the identity point itself is the generator. Thus the class of e has multiplicity ±1, not a nonunit multiple, in the sphere computation P09.

**P33b (FREE; Euclidean cap normalization).** The lower relative homology of (Δ^n,∂Δ^n) vanishes by the same pair sequence. P08, applied to the integral relative chains with coefficients R, now gives H^q(Δ^n,∂Δ^n;R)=0 for q≠n, and evaluation on e identifies H^n with R. A cocycle φ evaluating to 1 satisfies e⌢φ=[v_n]. Thus cap with a generator is an isomorphism R→H_0(Δ^n;R)=R. An arbitrary R-orientation changes that generator by a unit, preserving invertibility. All other degrees have zero source and target. Compatibility for the cofinal K proves that D_{ℝⁿ} is an isomorphism in every degree.

**P34 (FREE; open Euclidean subsets).** An open W⊂ℝⁿ is a countable union of bounded open boxes with rational endpoints and closure contained in W. Finite intersections of boxes are boxes or empty, and a nonempty box is homeomorphic to ℝⁿ, by the product of interval homeomorphisms. Homeomorphism invariance and P33 give duality for every such intersection. Induct on a finite family of boxes: the intersection of its last member with the previous union is the union of the corresponding intersections, a family of smaller size. P31 therefore gives duality for every finite union. Enumerate the boxes and apply P32 to their increasing finite unions. The empty set has zero chain and cochain groups and causes no exception. This proves duality for all open Euclidean subsets without a good-cover assumption on arbitrary chart intersections.

**P35 (FREE; arbitrary manifolds and the closed theorem).** A second-countable manifold has a countable chart cover: take a countable topological basis, retain members contained in charts, and for each retained member choose such a chart; these choices give a countable subcover of the chart cover. Choose coordinate opens homeomorphic to ℝⁿ. Every intersection of a new chart with a union of earlier charts is an open subset of that chart and therefore has duality by P34. Induction with P31 proves duality on finite chart unions; P32 gives it on M. For n=0 the same proof reduces to finite and then countable disjoint unions of points. We have proved

    D_M:H_c^q(M;R) ≅ H_{n−q}(M;R)       for every integer q.

For closed M, P26 gives the canonical form

    H^q(M;R) → H_{n−q}(M;R),   α ↦ [M]_o⌢α,

an isomorphism. It is the cap product on the singular complexes defined in P03, not an unspecified equivalence between groups. The two statements are Hatcher Theorems 3.35 and 3.30, respectively. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

## Integral consequences and the four consumers

**P36 (FREE; finite generation without triangulation).** A closed integrally oriented M has finitely generated integral homology and cohomology. Fix a finite cycle c representing [M]. For 0≤q≤n, every chain c⌢φ is a linear combination of the finitely many back (n−q)-faces of the simplices appearing in c. Let F be their span in C_{n−q}(M;Z); it is a finitely generated free abelian group. The subgroup F∩ker∂ is finitely generated by P02. By surjectivity of D_M, its image in H_{n−q}(M;Z) is all of homology, so that homology group is finitely generated. Higher homology vanishes by P19. Duality gives finite generation of cohomology and its vanishing outside degrees 0,…,n. This proof avoids importing finite triangulability, which would be inappropriate for general topological manifolds.

**P37 (FREE; four-dimensional torsion-freeness).** Let S be closed, connected and integrally orientable of dimension four, and suppose H_1(S;Z) is free. The group H_0 is Z: augmentation identifies all point classes because paths have boundary their endpoint difference, and every boundary has augmentation zero. Similarly a 0-cocycle is constant on paths, so H^0=Z. UCT gives

    H^1(S;Z) ≅ Hom(H_1(S;Z),Z),
    H^2(S;Z) ≅ Hom(H_2(S;Z),Z),

using freeness of H_0 and H_1, respectively. Hom into Z is torsion-free: if m f=0 with m≠0, evaluate on each argument and use torsion-freeness of Z. Thus H^2 is torsion-free. Duality gives H^3≅H_1 and H^4≅H_0, both free. H^0 and H^1 are torsion-free by the preceding formulas; all groups above degree four vanish. P36 makes all these groups finitely generated, so they are free. Also H_2≅H^2 and H_3≅H^1 are free. No Euler-characteristic hypothesis has been used. For a disconnected closed oriented S, apply this argument to its finitely many components: their H_1 groups are direct summands of the assumed free H_1(S), hence free, and their finite direct sums give the same torsion-freeness conclusion. Connectedness is needed for the particular rank formula in P38, not for torsion-freeness itself.

**P38 (FREE; exactly what Euler characteristic adds).** Write b_i=rank H_i(S;Z); these are finite by P36. Put χ(S)=Σ_{i=0}^4(−1)^i b_i. Duality and P37 give b_0=b_4=1 and b_3=b_1, so χ(S)=2−2b_1+b_2. If χ(S)=0, then b_2=2b_1−2. In particular, when H_1≅Z², the integral cohomology ranks in degrees 0,…,4 are (1,2,2,2,1). Euler characteristic determines this rank; it cannot by itself remove torsion.

**P39 (FREE; intersection form and unimodularity).** For a closed connected oriented four-manifold define

    Q_S(α,β)=⟨α∪β,[S]⟩,      α,β∈H²(S;Z).

It is bilinear by P03 and P24 and symmetric by P25 since (−1)^{2·2}=1. Torsion classes pair to zero because the target Z is torsion-free. In general put L=H²(S;Z)/torsion and G=H_2(S;Z)/torsion. P36 gives finite generation. UCT and the calculation of Ext in P08 identify the kernel of evaluation H²→Hom(H_2,Z) with its torsion subgroup: the Ext term is finite torsion, the target is torsion-free, and evaluation is onto. Thus evaluation induces an isomorphism e:L→Hom(G,Z). Duality induces an isomorphism d:L→G. By (4),

    Q_S(α,β)=e(β)(dα)=e(α)(dβ),

where the second equality is symmetry. Consequently the adjoint L→Hom(L,Z), α↦Q_S(α,−), is d^*e, an isomorphism. This is unimodularity. Since L is finitely generated free, its matrix in any integral basis has determinant ±1: the inverse adjoint is an integer matrix, so the determinants multiply to 1; conversely the adjugate formula gives an integer inverse when the determinant is ±1. Under the H_1-freeness hypothesis of P37 there is no torsion quotient to take, and Q_S itself is a unimodular form on H²(S;Z). Neither evenness nor a classification of rank-two forms follows just from this argument.

**P40 (FREE; top cohomology and the normalized generator).** If M is closed, connected and integrally oriented of dimension n, compose D_M in degree n with augmentation H_0(M;Z)→Z. By the defining cap formula this composite is exactly

    H^n(M;Z) → Z,       α ↦ ⟨α,[M]⟩.

It is an isomorphism by P35 and the description of H_0 in P37. Thus H^n≅Z, with the unique cohomology class evaluating to 1 as its orientation-dependent generator. For n=0, write [M]_o=ε[point], with ε∈{1,−1}. Its normalized top cohomology generator is the constant function ε, since its value on ε[point] is ε²=1. It is the constant function 1 precisely for the positive point orientation. A disconnected closed oriented manifold has one copy of Z for each component. Reversing the orientation negates both the chosen fundamental class and the normalized top cohomology generator. An unspecified orientation supplies existence of an isomorphism, not a canonical choice of sign.

**P41 (FREE; finite covers, transfer, and the degree factor).** Let p:N→M be an orientation-preserving covering of d sheets between closed connected oriented n-manifolds. Here orientation-preserving means that each local homeomorphism over an evenly covered ball sends the selected local generator to the selected local generator, using excision to identify the local groups. Then p_*[N]=d[M]. To prove it, fix y∈M and disjoint evenly covered balls about its d preimages. Excision and the simplex direct-sum decomposition for disjoint spaces identify H_n(N,N−p^{-1}{y}) with the direct sum of the d local groups. The fundamental class has the chosen generator in each summand. Each local homeomorphism maps that generator to o_y; the map from the direct sum to the local group is their sum. Therefore the local restriction of p_*[N] is d o_y, and injectivity in P19 proves the assertion. Naturality of cup and evaluation now gives

    ⟨p^*α∪p^*β,[N]⟩ = d⟨α∪β,[M]⟩.

There is also a chain transfer t:C_*(M;Z)→C_*(N;Z), sending a simplex to the sum of its d lifts. A simplex is contractible, so a lift is determined by one vertex lift; restriction to a face permutes the d choices. Thus ∂t=t∂ and p_*t=d id. Dualization gives T p^*=d id on cohomology. If H^q(M;Z) is torsion-free, p^* is injective, since its kernel is killed by d. This last argument is separate from unimodularity and from any calculation of the index of its image.

**P42 (FREE/CHARGED; the six-dimensional theorem and its substitution).** The following theorem and proof are FREE; the particular substitution is P42a. Let X be any closed connected simply connected smooth six-manifold. Forgetting smoothness gives the manifold of P01. Choose a point and one generator of its degree-six local homology. P13 supplies the unique extending integral orientation. P19 gives a unique [X]∈H_6(X;Z) with that entire family of local restrictions, and

    Z ≅ H_6(X;Z),       1 ↦ [X].

For every x, restriction H_6(X;Z)→H_6(X,X−{x};Z) is an isomorphism. This is consumer (c), obtained before P21 and independent of cap and cup. P40 then gives H^6(X;Z)≅Z. No middle-dimensional homology vanishing is asserted: simple connectivity alone does not imply it.

**P42a (CHARGED; the specified zero member).** Apply P42 to the actual zero member X₀ of the closed-center family after supplying its compact Hausdorff second-countable full real six-dimensional smooth structure and its independent simple-connectivity theorem. These geometric facts, rather than a homology assumption, are the inputs. The inverse of r↦r[X₀] is the ℤ-linear isomorphism required by the top-homology field identified in the endpoint annotation. Its value at [X₀] is 1, and [X₀] remains characterized by all its local restrictions. This substitution supplies the top-homology field only. The other homology field requires the separate premises in P49a.

**P43 (FREE/CHARGED; the four-dimensional substitution).** For consumer (a), orientability must be supplied in addition to the stated closedness and freeness of H_1. P37 gives torsion-freeness in every degree, componentwise if necessary. For the connected case used by the finite quotients, χ(S)=0 gives the rank formula of P38. For the finite affine torus quotients of the motivating application, orientability is supplied by the action, not by χ or H_1. The generic orientation arguments are P43a; the actual matrix verification and geometric substitutions are P43b–P43c.

**P43a (FREE; invariance and descent of homological orientation).** If a real invertible linear map A is joined to the identity by a continuous path of invertible linear maps, this path is a homotopy of the pair (ℝⁿ,ℝⁿ−{0}). P04 therefore makes A act as the identity on the local homology at zero. The coordinate sections of P11 and translation then identify the same orientation action at every point. To justify the translation assertion independently, translation sends a convex ball to its translate, and the translating family has locally constant sign starting with +1. On a sufficiently short parameter interval choose a small compact ball K contained in every translate of a fixed larger closed ball D. The translating homotopy sends the complement of D into the complement of K. P04 makes its map H_n(ℝⁿ | D)→H_n(ℝⁿ | K) independent of the parameter. Restriction to points and P10 give constancy of the local sign. Comparing overlapping parameter intervals transports the sign +1 from the identity to every translation.

An orientation on a manifold N descends through a covering p:N→S if changes between local lifts preserve its local generators. Choose an evenly covered coordinate open in S and one lift to N, and transport the local generators through that homeomorphism and excision. Another lift gives the same generators by the stated invariance, so the result is independent of the lift. These local sections agree on overlaps and define an orientation on S. In particular, for a free covering action whose deck transformations preserve orientation, the orientation descends to the quotient. This is a general theorem; the existence of the particular covering action remains an input.

**P43b (CHARGED; the actual tangent-lattice matrices).** For the paper's matrices T₁,T₂ in equation (T12), in their displayed basis,

    T₁ = ((1,0,−6,2),(0,−1,1,1),(0,−1,0,1),(0,0,0,1)),
    T₂ = ((1,6,0,−3),(0,0,−1,1),(0,1,0,0),(0,0,0,1)),

where the tuples are rows. The tangent-lattice maps are A_i=(T_i^{-1})ᵗ. Direct calculation gives T₁³=I, T₂⁴=I, and

    χ_{A₁}(t)=(t−1)²(t²+t+1),   χ_{A₂}(t)=(t−1)²(t²+1).

The characteristic polynomials can also be obtained from the displayed block upper-triangular matrices T_i; inversion and transposition preserve the indicated multisets of eigenvalues. Since t^m−1 has no repeated roots over ℂ, each A_i is semisimple. Its real fixed space is two-dimensional, and its complementary real two-plane has a pair of nonreal conjugate eigenvalues on the unit circle. Averaging an inner product over the finite cyclic group makes A_i orthogonal, so its restriction to that plane is a rotation. In particular det(A_i)=1. Conjugating the path which changes the rotation angle continuously to zero gives a path of real invertible maps from A_i to I. P43a, equivalently P04 on (ℝ⁴,ℝ⁴−{0}), makes its local action the identity. Together with translation invariance this proves the orientation-preserving property of the actual affine generators.

**P43c (CHARGED; the quotient consequences).** Once the actual affine actions are proved free and their quotient maps are proved coverings of closed connected four-manifolds, P43a and P43b descend the torus orientation. On overlaps their lifted quotient charts differ by the orientation-preserving deck transformations just checked. Once H_1≅Z² and χ=0 are proved for those actual quotients, P37–P38 give finite-free integral cohomology with ranks (1,2,2,2,1), P39 gives their unimodular integral intersection forms, and P41 applies to the torus covers. The group presentation, its abelianization, the actual free covering action and the Euler-characteristic computation are specific inputs. They have not been replaced by an unspecified torus action. Consumer (b) is P39 applied to these oriented S; consumer (d) is P40 with its closedness, connectedness and integral orientability hypotheses. Parity and the marked image lattices remain separate calculations.

## Necessary hypotheses and alternative proofs

**P44 (FREE; the missing-orientability counterexample).** The hypotheses “closed four-manifold, H_1 free, χ=0” alone do not imply the requested integral torsion-freeness or top cohomology. Let f:S³→S³ reflect one coordinate and let T_f=(S³×[0,1])/((x,1)∼(f(x),0)). It is a closed connected smooth four-manifold. Reflection acts by −1 on H_3(S³;Z): split the sphere into the two hemispheres exchanged by the reflection; the Mayer–Vietoris connecting map changes sign on exchange, while the equator is fixed. Cover the base circle of T_f by two arcs. Their preimages retract to S³ and their intersection retracts to two copies of S³. In degree j the Mayer–Vietoris map is, after choosing signs, the block matrix (x,y)↦(x+y,x+f_*y). Elementary row and column operations reduce it to blocks id and f_*−id. Exactness therefore gives

    0 → coker(f_*−id on H_j(S³)) → H_j(T_f)
      → ker(f_*−id on H_{j−1}(S³)) → 0.

It follows that H_0=Z, H_1=Z, H_2=0, H_3=Z/2 and H_4=0. Thus χ=0 and H_1 is free, but UCT gives H^4(T_f;Z)=Z/2. Following the fibre orientation once round the base reverses it, so the orientation cover has nontrivial monodromy. This also shows why (d) requires integral orientability; connectedness is separately required by the component formula in P40. P43 supplies the omitted orientability inference in the affine-quotient application. There is no gap in the orientable duality theorem proved above.

**P45 (FREE; what a finite cell computation would have to prove).** Suppose an explicitly given finite cellular or cubical cochain complex A^* is connected to C^*(S;Z) by a proved cohomology isomorphism, and an explicitly given map of such complexes represents the actual covering pullback. Integer kernel and image computations, with their integral bases, then suffice to calculate torsion-freeness, ranks and the image lattices. The proof is simply transport of ker(d_q)/im(d_{q−1}) through that isomorphism; integer Smith reduction preserves these quotients because its changes of basis are unimodular. For the intersection form one also needs a diagonal or an equivalent comparison preserving cup product and a top cycle normalized by local restriction. Additive ranks alone neither specify the form nor prove that a proposed matrix is its matrix. A dual-cell proof for an oriented triangulated manifold constructs dual blocks, compares their incidence numbers with the transposed cochain differential, and compares that chain equivalence with singular cap. It can avoid the compact-support proof once these constructions exist. Merely knowing that a smooth manifold has a finite cell decomposition does not provide them, and arbitrary topological manifolds cannot be assumed triangulable.

**P46 (FREE; an equivariant warning with a test case).** A periodic free resolution P_* of a finite cyclic group G has nonzero terms in every nonnegative degree. For a strict G-cochain complex A^*(T), the resolution construction to compare with the quotient is the total complex of Hom_{Z[G]}(P_*,A^*(T)); an equivalent tensor description must explicitly fix actions, duals and coefficient conventions. Identifying this construction with singular cohomology of the free quotient is a separate Cartan–Leray comparison, required as an input to this alternative and not used anywhere in P01–P44. It is not literally a bounded finite total complex. 

**P46a (FREE; the finite-truncation hypotheses and convention).** For this finite-matrix alternative assume A^q=0 for q<0 and that every A^q is a finitely generated free abelian group, with a specified action of G by cochain maps. Take P_p in nonnegative homological degrees, with left Z[G]-module conventions in both arguments of Hom. Write

    B^{p,q}=Hom_{Z[G]}(P_p,A^q),
    δ_h(f)=f∂_P,       δ_v(f)=d_Af,
    d_tot|_{B^{p,q}}=δ_h+(−1)^pδ_v.

The horizontal and vertical differentials commute because the action is by cochain maps; δ_h²=δ_v²=0, and the displayed sign makes the two mixed terms in d_tot² cancel. For the periodic cyclic resolution P_p=Z[G], evaluation at 1 identifies B^{p,q} with A^q as an abelian group, so it has finite integral rank. Only the finitely many pairs p,q≥0 with p+q≤N+1 are needed to compute cohomology in total degrees 0 through N, for N≥0. Indeed each total degree has only finitely many pairs, and H^j is the kernel of the outgoing degree-j differential modulo the image of the incoming degree-(j−1) differential. Retain the outgoing map from degree N to degree N+1. No negative vertical degrees or infinite-rank terms are allowed in this finite-matrix assertion. This proves the truncation assertion; it supplies no Cartan–Leray comparison by itself.

**P46b (FREE; the equivariant circle counterexample).** Nor may A be replaced by the exterior algebra H^*(T;Z) with zero differential using only the induced action on cohomology. For a direct counterexample, let C_m act freely on S¹ by rotation through 1/m of a turn, m>1. Its action on H^0 and H^1 is trivial. Using the two-term zero-differential complex Z in degrees 0 and 1 with trivial action would give, in total degree two, a summand H²(C_m;Z)=Z/m. Indeed, for G generated by g the periodic free resolution has differentials alternating g−1 and N=1+g+⋯+g^{m−1}. Its exactness can be checked on coefficients: ker(g−1) consists of constant coefficient vectors and equals ZN; ker(N) consists of vectors with coefficient sum zero and is the image of g−1, by taking successive partial sums of the coefficients. The augmentation has that same kernel. Applying Hom to a trivial Z-module makes these differentials alternate 0 and multiplication by m, so H²(G;Z)=Z/m and H¹(G;Z)=0. Since the proposed two-row complex has zero vertical differential, its degree-two total cohomology is Z/m. But S¹/C_m is a circle and has H²=0. The replacement has lost the chain information encoding the action, although the ordinary cohomology and its action are correct. An equivariant subdivision with m vertices and m edges retains that information; its nonzero cellular differential cannot be discarded equivariantly. Likewise the affine translations in a torus quotient must be retained in the equivariant complex or in the corresponding higher homotopies.

**P47 (FREE/CHARGED; comparison for the particular finite quotients).** General equivariant subdivision and comparison theorems would be FREE; the particular cells, matrices and marked comparison maps discussed here are CHARGED. This paragraph states an unproved alternative, not an established construction. The cellular remark accompanying the motivating finite-specialization proof does not exhibit the strict equivariant cubulation, its comparison to singular cochains, the pullback comparison, or the actual integer differential matrices. The assertion of a finite total complex needs the truncation qualification in P46. These are missing specifications of that alternative, not a contradiction of the orientable argument P37–P43. One possible completion is an invariant finite polyhedral subdivision of the torus for the actual finite affine action, followed by an equivariant triangulation and its quotient. For rational affine maps, intersecting the finitely many translated cell decompositions and then subdividing faces is a plausible explicit construction; its boundary identifications and equivariance must actually be proved. Once the cells and comparison are supplied, the resulting quotient complex may shorten the calculation of the specific image lattices. No such complex or row reduction is asserted by the present proof. The main proof of unimodularity also leaves the application's parity assertion separate: evenness requires additional geometric information, for example its stated characteristic-class argument, or a direct cup-product computation.

**P48 (FREE; choice of route to the four conclusions).** For (c), P09–P20 and P13 are sufficient, together with the elementary relative theory P03–P07; P21–P41 are unnecessary. For (a), UCT gives the degree-two torsion-freeness immediately from H_1 free, and duality gives the remaining degrees. For (b), the actual cap map, cup product, evaluation identity and UCT give unimodularity by P39; graded commutativity gives symmetry. For (d), the degree-n instance of duality gives the evaluation isomorphism P40. A top-homology isomorphism alone does not prove (d) by UCT: an uncontrolled Ext¹(H_{n−1},Z) could be its kernel. The orientation-cover route avoids proving that smooth chart determinants, or a complex atlas, induce a homological orientation. It is particularly economical for a simply connected X. For S one instead needs the orientation-preserving quotient argument, because S need not be simply connected.

**P49 (FREE/CHARGED; the conditional six-dimensional homology implication).** The following implication is FREE. Let X be any closed connected integrally oriented six-manifold. If independently established information gives H_1(X;Z)=H_2(X;Z)=0, then UCT gives H^1=H^2=0: degree one uses H_0=Z, and degree two uses H_1=0. Duality then gives H_5=H_4=0. No H_3 hypothesis is needed for this particular conclusion. If H_3=0 is also independently known, then these vanishings together with P19 and H_0=Z give the integral homology of the six-sphere in every degree. The generic implication does not depend on the motivating family.

**P49a (CHARGED; the actual low-degree inputs and application).** Apply P49 to the actual X₀ with the orientation of P42a only after supplying its independently proved low-degree vanishings. Simple connectivity gives H_1=0 by the degree-one Hurewicz theorem, whose precise statement is H_1(X;Z)≅π_1(X)^{ab} for a path-connected space; H_2=0 remains an additional premise for H_4=H_5=0. To obtain the full vanishing field in degrees 2 through 5, also supply H_3=0. Neither the fundamental class nor the left-edge ranks of a spectral sequence already derived using the homology assumptions supply these premises. This keeps the implication separate from any argument that originally deduced those ranks from the desired vanishings.

**P50 (FREE/CHARGED; precise conclusion).** P01–P41 and the mathematical assertions of P44–P46 and P48 are FREE, including their added subparagraphs. Within P42, the closed simply connected six-manifold theorem and its proof are FREE; substituting the actual X₀ and supplying its verified hypotheses in P42a is CHARGED. Within P43, invariance of Euclidean homological orientation under translations and paths of invertible linear maps, and descent through an orientation-preserving covering action, are FREE (P43a); checking the actual matrices A₁,A₂, constructing the particular quotient manifolds, and supplying their H_1 and Euler-characteristic calculations are CHARGED (P43b–P43c). The implication in P49 from its stated low-degree vanishings to H_4=H_5=0 is FREE; obtaining the premises for the actual X₀ and applying it in P49a is CHARGED. P47's particular cells, matrices and marked comparison maps are CHARGED; any general equivariant subdivision or comparison theorem used to produce them is FREE. The proposed construction in P47 remains an unproved alternative, not an established theorem. All orientation, local-restriction, sign, coefficient and connectedness choices used in the four conclusions have been specified. The unresolved inputs concern the particular quotient models and the proposed cellular replacement; none is an assumption in the proof of the singular Poincaré-duality theorem. The references actually used are Hatcher, *Algebraic Topology*, Chapter 2, Theorem 2.20 and Proposition 2.21; Chapter 3, Theorems 3.2 and 3.11, Theorem 3.26 (oriented part), Lemma 3.27, Theorems 3.30 and 3.35, and Lemma 3.36. The numbered statements have been checked against the author's chapter files linked above. No theorem number from Bredon or Fulton is attached to a result not taken from those books.
