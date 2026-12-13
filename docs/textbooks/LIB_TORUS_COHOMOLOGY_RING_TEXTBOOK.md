# LIB_TORUS_COHOMOLOGY_RING — accepted canonical ordinary mathematical proof

Model: Codex (GPT-6). Reasoning effort: xhigh.

2026-10-20. Accepted after the independent ordinary mathematical review by the review2-torus-ring seat, whose verdict was **ACCEPT WITH LISTED CORRECTIONS**. Both numbered corrections are incorporated.

Original draft: [LIB_TORUS_COHOMOLOGY_RING_TEXTBOOK_DRAFT.md](LIB_TORUS_COHOMOLOGY_RING_TEXTBOOK_DRAFT.md), SHA-256 `f7a9c015cbfe2a774e9aef476b0cd5c1b2e72fbcb28b96d6df9dd4b288e860ae`.

Independent review: [LIB_TORUS_COHOMOLOGY_RING_TEXTBOOK_REVIEW.md](LIB_TORUS_COHOMOLOGY_RING_TEXTBOOK_REVIEW.md), SHA-256 `5884664799593fd6df56170e90fcbce00d0f3805d6116436252319a703854b32`.

Corrections incorporated:

1. Added P003a, the reviewer's source and intended-receipt metadata, identifying the paper claim, N04h–N04k, the required marking and compatibility statements, and the separate CHARGED application to fixed characters and inverse-action monodromy. The formal identifiers in this metadata are retained as required by the review; they are not part of the ordinary mathematical proof.
2. Corrected P041's restricted coordinate class to a_{b−1}, with 1≤a,b≤r and target coordinates a₀,…,aᵣ₋₁; made the corresponding permutation factors a_{σ(a)−1} explicit. The determinant, its sign and the empty-degree convention are unchanged.

Rejected corrections: **none**. No extra topological hypothesis is introduced. The complete original draft follows, unchanged except for these two corrections. P001–P047 retain their labels; P003a is metadata, not a new mathematical premise. The historical author-draft status below is superseded by this acceptance header. Acceptance concerns the ordinary mathematics only: it does not certify the revised decomposition, formal signatures, a Lean implementation, the fixed-lattice identifications, or any singular-to-sheaf or Leray comparison.

# Integral singular cohomology of a torus, with its character marking

Model: Codex (GPT-6). Reasoning effort: xhigh.
2026-10-20. Ordinary mathematical author draft. All results and inputs below are FREE, meaning standard reusable mathematics. There are no CHARGED inputs. Paragraph labels P001–P047 are stable mathematical references.

## The assertion and conventions

**P001 — Theorem (FREE).** Put S = ℝ/ℤ and Tⁿ = Sⁿ, with coordinates numbered 0,…,n−1. For every topological space X, integral singular cohomology has a natural associative unital graded ring H*(X) = ⨁ᵣ≥₀ Hʳ(X;ℤ), with multiplication induced by the front-face/back-face cup product. For homogeneous a,b of degrees p,q, respectively, a∪b = (−1)ᵖᑫ b∪a. There is a unique e ∈ H¹(S;ℤ) taking value +1 on the loop t↦[t]. For v ∈ ℤⁿ set χᵥ(x)=Σⱼvⱼxⱼ and αₙ(v)=χᵥ*e. The map αₙ is linear, all its values have square zero, and it induces a graded ℤ-algebra isomorphism

κₙ : Λ*(ℤⁿ) → H*(Tⁿ;ℤ), κₙ(v₁∧⋯∧vᵣ)=αₙ(v₁)∪⋯∪αₙ(vᵣ).

In particular Hʳ(Tⁿ;ℤ) is free of rank binomial(n,r), including zero rank for r>n. For an integral m-by-n matrix L and f_L:Tⁿ→Tᵐ, x↦Lx, one has f_L*κₘ=κₙΛ*(Lᵗ). The same formula holds for x↦Lx+a. The topological statement uses no manifold orientation or duality theorem.

**P002 — Conventions (FREE).** All chains and tensor products have coefficients ℤ. Chain degree is nonnegative; groups in negative degrees are zero. H⁰ and H₀ are unreduced. A total cohomology class has finitely many nonzero homogeneous components. The ring of the empty space is the zero ring, with its permitted equality 1=0. T⁰ is one point, Λ⁰(0)=ℤ, and empty products and the determinant of the empty matrix equal 1. Coordinate subtori carry their increasing coordinate order. A character vector represents a covector on the period lattice: its value on w is Σⱼvⱼwⱼ. This convention is the reason for Lᵗ in P001.

**P003 — Route and standard inputs (FREE).** We use the pairing of cup products with iterated cross products of positive coordinate loops. The additive computation comes from the two-arc Mayer–Vietoris sequence for S×X, not from a multiplicative cellular comparison. The background topological inputs are singular homotopy invariance, the singular Mayer–Vietoris long exact sequence for an open cover, and the homology identification for a disjoint union; their precise uses are stated in P006 and P026. For the prism theorem see Hatcher, *Algebraic Topology*, Theorem 2.10; for small chains see Proposition 2.21; for the resulting open-cover sequence see §2.2, “Mayer–Vietoris Sequences” ([book](https://pi.math.cornell.edu/~hatcher/AT/AT%2B.pdf)). The only background algebraic input beyond elementary module algebra is that a subgroup of a free abelian group is free, and free modules are projective. The needed special case of universal coefficients is proved in P030. No general Künneth theorem, cellular cup product, Poincaré duality, or sheaf comparison is assumed.

**P003a — Source and intended receipt (metadata).** This proof supplies the generic singular-cohomology assertion used in `~/S6-three-steps-V8.tex`, subsection “The integral transfer page from the local models” (`sec:page`), equation `eq:torus-exterior` and its following monodromy sentence (paper lines 1028 and 1050–1055). Its immediate receipt is N04h, “Natural marked torus cup ring,” in `~/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_LEDGER.md` (lines 2563–2634), with destination `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`, namespace `SingularIntegralCohomology`. The required total equivalence is `marking (n : ℕ) : ExteriorAlgebra ℤ (Fin n → ℤ) ≃ₐ[ℤ] Total (torus n)`; `gradedMarking (n r : ℕ) : (⋀[ℤ]^r (Fin n → ℤ)) ≃ₗ[ℤ] Coh (torus n) r` is its homogeneous restriction. P031 fixes `circleGenerator_period`; P033 and P036 give `marking_generator`; P040 gives `gradedMarking_product`. P007–P013 provide the actual cup product, its cocycle representative and descent (`cupCycle_cochain`, `cup_representative`), the all-space ring (`gradedRing`, `gradedRing_mul`), and its pullback (`totalPullback`, `totalPullback_of`). The same marking supplies N04i `marking_natural` by P042, N04j `marking_affine` by P043, and N04k `marked_period` by P038. Applying this result to the paper's fixed lattice, named classes and inverse-action monodromy convention is a separate CHARGED application. No sheaf-cohomology or Leray comparison is asserted here.

## The singular cup ring

**P004 — Chains and cochains (FREE).** Let Δʳ={(t₀,…,tᵣ):tᵢ≥0,Σtᵢ=1}. The free abelian group Cᵣ(X) has one generator for each continuous σ:Δʳ→X. If i₀<⋯<iₖ, write σ[i₀,…,iₖ] for restriction along the affine map sending vertex j to vertex iⱼ. Put ∂σ=Σᵢ₌₀ʳ(−1)ⁱσ[0,…,î,…,r] for r>0 and ∂=0 in degree zero. Deleting two vertices in opposite orders gives identical restrictions with opposite signs, proving ∂²=0. Put Cʳ(X)=Hom(Cᵣ(X),ℤ), δa=a∂, Zʳ=ker δ, Bʳ=im δ, and Hʳ=Zʳ/Bʳ. Define Zᵣ,Bᵣ,Hᵣ similarly. In degree zero B⁰=B₋₁=0.

**P005 — Evaluation and representatives (FREE).** If δa=0 and ∂z=0, set ⟨[a],[z]⟩=a(z). Changing z by ∂c changes this by δa(c)=0; changing a by δb changes it by b(∂z)=0. This defines a bilinear pairing Hʳ(X)×Hᵣ(X)→ℤ. A continuous f:X→Y induces f#σ=f∘σ, which commutes with ∂, and f*a=a∘f#, which commutes with δ. Thus ⟨f*u,z⟩=⟨u,f*z⟩. These statements concern the actual quotient classes, not a chosen splitting of cohomology.

**P006 — Homotopy invariance used here (FREE input).** A homotopy between f,g:X→Y gives a prism operator P:Cᵣ(X)→Cᵣ₊₁(Y) with ∂P+P∂=g#−f#. Consequently f*=g* on homology and f*=g* on cohomology: on a cocycle a the cochain aP is a primitive of g*a−f*a. We use this for interval contractions and translations. We also use its elementary path consequence [u followed by v]=[u]+[v] when endpoints match, interpreted as a chain equality modulo boundaries; the two-edge broken path and the direct parametrization bound the image of a triangle. A path followed by its reverse is null-homotopic, so reversal negates its homology contribution. These are consequences of the same singular prism construction, including paths with endpoints held fixed.

**P007 — Definition of cup product (FREE).** For a∈Cᵖ(X), b∈Cᑫ(X), define the cochain a∪b by

(a∪b)(σ)=a(σ[0,…,p]) b(σ[p,…,p+q]).

Extend this prescription linearly in the chain σ. The common vertex p belongs to both faces. The formula is bilinear in a,b, also when p=0 or q=0. It fixes the sign and order of every product in this proof.

**P008 — Leibniz identity (FREE).** One has δ(a∪b)=δa∪b+(−1)ᵖa∪δb. To verify it on σ:Δᵖ⁺ᑫ⁺¹→X, expand the first term on the right as

Σᵢ₌₀ᵖ⁺¹ (−1)ⁱ a(σ[0,…,î,…,p+1]) b(σ[p+1,…,p+q+1]),

and the second as

Σⱼ₌ₚᵖ⁺ᑫ⁺¹ (−1)ʲ a(σ[0,…,p]) b(σ[p,…,ĵ,…,p+q+1]).

The term i=p+1 in the first sum and the term j=p in the second have the same unsigned expression and opposite signs. The remaining i≤p terms are exactly the faces obtained by deleting a vertex before or at the cut; the remaining j>p terms are the faces obtained after the cut. Together they are δ(a∪b)(σ). This also proves the endpoint cases p=0 and q=0. It is the identity of Hatcher, Lemma 3.6.

**P009 — Descent (FREE).** Products of cocycles are cocycles by P008. If δa=δb=0, then (δu)∪b=δ(u∪b), while a∪δv=(−1)ᵖδ(a∪v). Here the first formula is needed only for p>0 and the second only for q>0; there are no degree-zero coboundaries. Changing representatives one at a time therefore gives a well-defined bilinear product Hᵖ(X)×Hᑫ(X)→Hᵖ⁺ᑫ(X). Its representative is exactly [a∪b]. In particular no product transported from an unrelated additive isomorphism has been substituted.

**P010 — Associativity (FREE).** For cochains a,b,c of degrees p,q,r, evaluation of either (a∪b)∪c or a∪(b∪c) on σ gives

a(σ[0,…,p]) b(σ[p,…,p+q]) c(σ[p+q,…,p+q+r]).

This follows because composing the two affine face inclusions selects the displayed vertices in the displayed order. Associativity in ℤ makes the expressions equal. Equality on the free chain generators is equality of cochains, and P009 gives associativity on classes. All degree-zero cases are included.

**P011 — Unit (FREE).** The degree-zero cochain ε_X taking value 1 on every point is closed: on an edge its coboundary is 1−1. Evaluation on the first, respectively last, vertex shows ε_X∪a=a=a∪ε_X. Its class 1_X is a two-sided unit. If X is empty these equalities hold in the zero group. If X is nonempty and path connected, a degree-zero cocycle is constant, because its values agree at the endpoints of every path; hence H⁰(X)=ℤ·1_X.

**P012 — Total ring and integer scalars (FREE).** For finite-support families a=(aᵣ), b=(bᵣ), put (ab)ₖ=Σₚ₊ᑫ₌ₖaₚ∪bᑫ. The support lies in the finite sum of the two supports. Distributivity follows from bilinearity; associativity follows by expanding the finite sums over triples p+q+r=k and applying P010. The family with 1_X in degree zero and zero elsewhere is a unit. These facts give an ordinary associative ring, graded by the indicated direct sum. The map ℤ→H*(X), m↦m1_X, is central, since both left and right multiplication by it are integer scaling. Thus H*(X) is a ℤ-algebra. An ordinary commutative-ring assertion is not made: graded commutativity has a sign.

**P013 — Multiplicative naturality (FREE).** Restriction to a face commutes with composition by f. The formula in P007 therefore gives f*(a∪b)=f*a∪f*b on cochains. Also f*ε_Y=ε_X. On classes and then on finite-support families this makes f*:H*(Y)→H*(X) a degree-preserving ℤ-algebra homomorphism, whose restriction in degree r is the cohomological pullback. Identity and composition follow from precomposition of cochains.

**P014 — The tensor diagonal (FREE).** On the total tensor complex C(X)⊗C(X), put d(u⊗v)=∂u⊗v+(−1)ⁱu⊗∂v when u has degree i. Define

D(σ)=Σᵢ₌₀ʳ σ[0,…,i]⊗σ[i,…,r], τ(u⊗v)=(−1)ⁱʲv⊗u.

Here τ is the signed switch, not the unsigned permutation. Its chain-map identity follows directly by applying d and comparing the signs in the two summands. The diagonal D is a chain map: its component in bidegree (p,q) after taking a boundary can be tested against arbitrary p- and q-cochains; the resulting equality is exactly the expansion in P008. These tests separate elements because the chain groups and their tensor products have the simplex and paired-simplex bases. D is natural in X. Its two iterated diagonals both sum over all cuts 0≤i≤j≤r, and are therefore equal after the usual tensor associator. Multiplying the evaluations of a,b on D is precisely P007.

**P015 — A contraction on a simplex (FREE).** For the convex simplex Δᵐ choose its first vertex o. Cone a singular q-simplex σ to o by

sσ(t₀,…,t_q₊₁)=t₀o+(1−t₀)σ(t₁/(1−t₀),…,t_q₊₁/(1−t₀))

when t₀<1, with value o at t₀=1. Continuity at that vertex follows because Δᵐ is bounded and the second summand is multiplied by 1−t₀. The first face of this cone is σ; its remaining faces are the cones of the corresponding faces of σ, with shifted signs. Consequently ∂s+s∂=id−P, where P sends a zero-chain to its augmentation times [o] and vanishes in positive degrees. For q=0 this is the explicit identity ∂[o,σ]=[σ]−[o]. Let h on C(Δᵐ)⊗C(Δᵐ) be s⊗id+P⊗s; in the second summand P is zero except when the first degree is zero. Expanding the tensor differential cancels the terms in which a boundary passes s, giving dh+hd=(id−P)⊗id+P⊗(id−P)=id−P⊗P. Thus every positive-degree cycle in this tensor complex has the specified primitive hz.

**P016 — A natural homotopy between D and τD (FREE).** Here is a construction rather than an appeal to an unspecified commutativity homotopy. Set K₀=0. Suppose K is constructed naturally in degrees below m and satisfies dK+K∂=D−τD there. In C(Δᵐ)⊗C(Δᵐ), for the identity simplex ιₘ, form

zₘ=(D−τD)(ιₘ)−Kₘ₋₁(∂ιₘ).

For m>0, dzₘ=0: use the chain-map identities for D,τ and the preceding homotopy identity on ∂ιₘ, whose boundary is zero. Put kₘ=h zₘ using P015, and define Kₘ(σ)=(σ#⊗σ#)kₘ on every generator σ:Δᵐ→X. Then dKₘ(σ)=(D−τD)(σ)−Kₘ₋₁(∂σ). This construction is natural because composing σ with a continuous map composes both factors of its pushforward. In degree zero D=τD, so the induction starts. K has degree +1 and is defined on all singular chains. The chosen cones need not commute with face maps: the correction K(∂ιₘ) is exactly what ensures the homotopy identity on faces.

**P017 — Graded commutativity (FREE).** Let a,b be cocycles of degrees p,q. On the total tensor complex define F to be a⊗b in bidegree (p,q) and zero in the other bidegrees of total degree p+q. The equation Fd=0 is the pair of cocycle conditions. Evaluating P016 gives

a∪b−(−1)ᵖᑫb∪a = δ(FK)

as cochains of degree p+q; FK here means F composed with K in degree p+q−1. If p+q=0, both products already coincide on points and this primitive is taken to be zero. This proves the sign formula on cohomology for every space. This is the conclusion of Hatcher, Theorem 3.11, established here with a tensor-diagonal homotopy.

**P018 — A small normalization and a warning (FREE).** Every degree-one cocycle a vanishes on a constant edge: evaluate δa on the constant triangle to obtain a(edge)−a(edge)+a(edge)=0. This will remove all correction terms in P023. For a degree-one cohomology class, graded commutativity alone implies only 2a²=0. It does not justify a²=0 over ℤ. The square-zero argument for torus characters is instead P034.

## Cross products and the additive computation

**P019 — The point and path components (FREE).** For a point there is one singular simplex cᵣ in each degree. For r>0, ∂cᵣ is cᵣ₋₁ when r is even and zero when r is odd, by summing alternating signs. Thus H₀(point)=ℤ and higher homology vanishes. In any space, boundaries of edges are endpoint differences, and any two points joined by a path differ by such a boundary. Conversely augmentation within each path component kills every edge boundary. Hence H₀ is free on path components, and for a nonempty path-connected space its positive point class generates H₀≅ℤ. The analogous degree-zero cohomology statement was P011.

**P020 — The edge cross product, including its actual recursion (FREE).** For a list w=[w₀,…,w_q] of vertices let ∂w be its alternating formal boundary, and let c_z prepend vertex z. Formal lists are retained even when vertices repeat. In augmented degree zero, the boundary of [w₀] is the empty list; the cone identity is ∂c_z+c_z∂=id. For an edge v=[v₀,v₁], define a formal chain E_q(v,w) in the product of the two affine simplices by

E₀(v,[w₀])=[(v₀,w₀),(v₁,w₀)],

E_q(v,w)=c_(v₀,w₀)((v₁,w)−(v₀,w)−E_q₋₁(v,∂w)) (q>0),

where (vᵢ,w) means the list [(vᵢ,w₀),…,(vᵢ,w_q)], and E is extended linearly in each formal-chain argument. Realize each list as its affine simplex in Δ¹×Δᑫ. For singular σ:Δ¹→X and ρ:Δᑫ→Y, push E_q forward by σ×ρ. Extending bilinearly gives σ×ρ and then C₁(X)×C_q(Y)→C_q₊₁(X×Y). Point cross products insert a fixed coordinate. This recursive choice is sufficient; no all-degree shuffle formula is required.

**P021 — Boundary and descent (FREE).** The edge product satisfies

∂(u×z)=(∂u)×z−u×∂z.

At q=0 this is the boundary of the displayed edge. At q>0, the chain inside the cone in P020 is a cycle: its boundary is the difference of the two copies of ∂w minus the same difference supplied by the induction hypothesis for E_q₋₁(v,∂w); the remaining term contains ∂²w=0. The cone identity therefore gives precisely the asserted boundary. The degree-zero augmentations give the same cancellation when q=1. Composition of the two singular maps commutes with every vertex construction, proving naturality. The product of cycles is a cycle, and if z is a boundary while u is closed the formula makes u×z a boundary, with a minus sign.

For completeness, independence of the left homology representative also holds. For a triangle t and a q-simplex w define its product recursively by coning (∂t)×w+t×∂w at the first product vertex, with the degree-zero product obtained by point insertion. The boundary of the expression being coned is zero: the two mixed terms cancel by the edge formula and ∂²=0. This gives ∂(t×z)=(∂t)×z+t×∂z. When z is closed, replacing u by u+∂t changes its product by a boundary. These constructions, extended linearly, produce a natural bilinear homology product H₁(X)×H_q(Y)→H_q₊₁(X×Y). Only left degrees 0,1,2 are involved.

**P022 — First-vertex property (FREE).** Every formal simplex appearing in E_q(v,w) begins at a vertex whose first coordinate is v₀. For q=0 this is the first vertex of the displayed edge; for q>0 it is the vertex prepended by the cone. The same assertion holds when w is replaced by any one of its faces. This concerns the written linear combination before any cancellation, and so remains true term by term.

**P023 — The precise cup–cross evaluation lemma (FREE).** If a is a degree-one cocycle on X and b any degree-q cochain on Y, then for all u∈C₁(X), z∈C_q(Y),

(pr_X*a∪pr_Y*b)(u×z)=a(u)b(z).

It suffices to use simplex generators σ,ρ. For q=0 the unique product edge has first projection σ and its last vertex has second projection ρ, giving the formula. For q>0 use the cone expression P020. The cone on (v₁,w) has first edge projecting to σ and remaining q-face projecting to ρ, hence contributes a(σ)b(ρ). The cone on (v₀,w) has constant first-projection edge, hence contributes zero by P018. Every simplex in the correction E_q₋₁(v,∂w) starts with first coordinate v₀ by P022; after coning at (v₀,w₀), its first-projection edge is also constant and contributes zero. This proves the identity for the recursive product, without changing its chain representative. In particular if b,u,z are closed, descent and P005 give

⟨pr_X*[a]∪pr_Y*[b], [u]×[z]⟩=⟨[a],[u]⟩⟨[b],[z]⟩.

**P024 — The positive circle class (FREE).** Write ℓ(t)=[t], 0≤t≤1, based at 0, and let l=[ℓ]∈H₁(S). For an arbitrary space X write s:X→S×X for x↦(0,x) and π:S×X→X for projection. The map z↦l×z has π*(l×z)=0. Indeed π factors as the product of S→point with id_X followed by point×X≅X, and H₁(point)=0; use naturality and bilinearity from P021. Also π*s*=id.

**P025 — Circle-cover topology (FREE).** Let U=S\{0} and V=S\{[1/2]}. Quotient coordinates identify U with (0,1) and V with (−1/2,1/2), and identify U∩V with the disjoint arcs A=(0,1/2), B=(1/2,1). These identifications follow by choosing the indicated unique representative; locally the quotient map is a homeomorphism on intervals of length less than 1. Each arc contracts to a point by straight-line interpolation in its representative interval. Products of these contractions with id_X show U×X and V×X homotopy equivalent to X, and (U∩V)×X homotopy equivalent to X⊔X. For the disjoint union, every singular simplex lies in one summand because its domain is connected; the chains and their boundaries therefore split, proving the stated homology direct sum. All inclusions, followed by projection to X, induce the identity on each X summand. A chosen constant-circle section can be moved to s through a path in S, giving the same homology map by P006.

**P026 — Mayer–Vietoris and its sign (FREE).** The open-cover Mayer–Vietoris theorem used here says that, for W=U′∪V′, the sequence

⋯→H_k(U′∩V′)→H_k(U′)⊕H_k(V′)→H_k(W)→H_k₋₁(U′∩V′)→⋯

is exact, with first map (i*,−j*) and second map the sum of the inclusions. The connecting homomorphism sends a small cycle c=u+v to the class of ∂u in the intersection, since ∂v=−∂u. This is the usual theorem from the short exact sequence of small singular chains and the small-chain equivalence for an open cover.

Apply it to P025, with intersection components ordered A,B. Its first map becomes (a,b)↦(a+b,−a−b), its second becomes (a,b)↦s*(a+b), and the connecting map has image {(−b,b)}. Let ∂_S:H_k₊₁(S×X)→H_k(X) be its B component. Then ∂_S(l×z)=z. To check the sign, represent the positively oriented circle by the path from [1/4] to [3/4] in U followed by the path from [3/4] to [5/4]=[1/4] in V. This concatenation is the translate of ℓ; subdivision and the translation homotopy make its chain class l. Cross its two edge chains with a cycle representing z. The first summand has boundary [3/4]×z−[1/4]×z, giving (−z,z) in (A,B). This is exactly the connecting-map prescription above. The use of the two-edge representative is legitimate by P021.

**P027 — The circle splitting (FREE).** For k≥0 the map

H_k₊₁(S×X) → H_k₊₁(X)⊕H_k(X), c↦(π*c,∂_S c)

is an isomorphism with inverse (a,b)↦s*a+l×b. It sends that inverse to (a,b), by P024, P026 and exactness. To prove the other composite is the identity, subtract l×∂_S c from c. The difference has zero connecting class, hence is s*a for some a by exactness. Projection gives a=π*c, because projection kills l×∂_S c. In degree zero, the same exact sequence says s*:H₀(X)→H₀(S×X) is surjective, and π*s*=id makes it an isomorphism. Thus this additive splitting holds for arbitrary X without any freeness assumption on its homology.

**P028 — Coordinate-subtorus basis (FREE).** Define u₀ to be the positive point class of T⁰, and define uᵣ₊₁ by transporting l×uᵣ along S×Tʳ≅Tʳ⁺¹, with the new circle in coordinate 0. For an increasing tuple I=(i₁<⋯<iᵣ) in {0,…,n−1}, let ι_I:Tʳ→Tⁿ insert its coordinates in those positions and zeros elsewhere, and put z_I=(ι_I)*uᵣ. There is one empty tuple and z_∅ is the origin's point class.

We prove by induction on n that the z_I of size r form a basis of H_r(Tⁿ) for every r. For n=0 this is P019. In the splitting Tⁿ⁺¹=S×Tⁿ, subsets omitting 0 are tail-coordinate subtori: P027 sends their classes to (the corresponding old z_I,0). Subsets containing 0 are l crossed with the corresponding old subtorus class, by naturality of P021 and the recursive definition of u; P027 sends them to (0,the corresponding old z_I). These are the two bases of the direct summands. Degree zero uses the separate H₀ statement of P027. This proves both spanning and independence, with no rank-only argument.

**P029 — Ranks and normalization (FREE).** There are binomial(n,r) increasing r-element subsets, by separating subsets according to whether they contain 0, with the initial cases at n=0. P028 therefore proves that all torus homology groups are finite free of those ranks, and vanish for r>n. In degree n, the sole basis element is uₙ, with the order 0,…,n−1. At n=1, P027 and P026 say that l is the positive generator of H₁(S), and H_r(S)=0 for r>1. In degree one for general n, the basis is given by the positive individual coordinate loops.

## Evaluation, characters, and the exterior algebra

**P030 — The free-homology evaluation lemma (FREE).** Let C be a nonnegative chain complex of free abelian groups. In degree r>0 suppose H_r₋₁(C) is free. Then evaluation

Hʳ(Hom(C,ℤ)) → Hom(H_r(C),ℤ)

is an isomorphism. Here is a proof of precisely this special case of universal coefficients. The quotient C_r/Z_r is the subgroup B_r₋₁ of the free group C_r₋₁, hence is free. Thus 0→Z_r→C_r→B_r₋₁→0 splits. A functional on H_r lifts to a functional on Z_r vanishing on B_r, and this splitting extends it to C_r. The extension is a cocycle, proving surjectivity. If a cocycle evaluates to zero on H_r, it vanishes on Z_r and factors as h∂ through B_r₋₁. The sequence 0→B_r₋₁→Z_r₋₁→H_r₋₁→0 splits by the hypothesis. The sequence 0→Z_r₋₁→C_r₋₁→B_r₋₂→0 also splits because its last group is free; for r=1 that group is zero. Extend h across these two splittings to b:C_r₋₁→ℤ. Then a=b∂=δb, proving injectivity. In degree zero, C₀=Z₀, so cocycles are exactly the maps C₀/B₀→ℤ, giving the same evaluation isomorphism without a hypothesis. Although the proof chooses splittings, the isomorphism itself is the canonical evaluation from P005 and is natural. This is the zero-Ext case of Hatcher, Theorem 3.2; no splitting of a general UCT sequence is declared natural.

**P031 — The circle generator (FREE).** Apply P030 to the circle using P029. There is a unique e∈H¹(S) with ⟨e,l⟩=1, because H₁(S)=ℤl and evaluation is an isomorphism. Evaluation also identifies H²(S) with Hom(H₂(S),ℤ)=0, since H₁(S) is free. Thus e∪e=0. In degree zero H⁰(S)=ℤ, and all higher degrees vanish by the same argument. This constructs e by its period, rather than making an unspecified sign choice in a rank-one isomorphism.

**P032 — Period loops (FREE).** For w∈ℤⁿ let ℓ_w(t)=[tw] in Tⁿ. Its class is Σⱼwⱼz_{ {j} }. Indeed, in ℝⁿ compare the straight segment from 0 to w with the staircase that moves through each coordinate by wⱼ integer unit steps, using reversed steps for negative entries. Linear interpolation between these paths holds both endpoints fixed; after projection to Tⁿ it is a based homotopy. Each unit step projects to the positive coordinate loop, or its reverse, because the other coordinates and the starting endpoint are integral. The concatenation identity of P006 gives the sum. For n=1 this also shows that t↦[kt] has class kl for every integer k, including k=0 and k<0. No classification of all maps to the circle is needed for this calculation.

**P033 — Linear, natural degree-one marking (FREE).** Define χᵥ and αₙ as in P001. These are continuous characters since addition and integer multiplication on S are continuous. Their composites with ℓ_w are t↦[tΣⱼvⱼwⱼ]. By P005, P031 and P032,

⟨αₙ(v),[ℓ_w]⟩=Σⱼvⱼwⱼ.

The degree-one evaluation is injective by P030 because H₀(Tⁿ)=ℤ. Taking periods against the coordinate-loop basis therefore proves αₙ(v+v′)=αₙ(v)+αₙ(v′), αₙ(kv)=kαₙ(v), and αₙ is the isomorphism with the dual of that basis. Equivalently αₙ(v)=Σⱼvⱼaⱼ where aⱼ=prⱼ*e. For L as in P001, χᵥ∘f_L=χ_(Lᵗv) by rearranging the finite sums, so f_L*αₘ(v)=αₙ(Lᵗv). This proves degree-one naturality directly, before knowing the ring is an exterior algebra.

**P034 — Squares and anticommutation (FREE).** For every v, multiplicative naturality and P031 give

αₙ(v)∪αₙ(v)=χᵥ*(e∪e)=0.

In particular aⱼ²=0. Since αₙ is linear, expanding the square of αₙ(v+w) and subtracting the two zero squares proves αₙ(v)∪αₙ(w)+αₙ(w)∪αₙ(v)=0. Thus the degree-one products anticommute without dividing by 2, and without relying on torsion-freeness of H²(Tⁿ). This proof can be used even before the general sign theorem P017.

**P035 — Exterior algebra and its basis (FREE).** For a free abelian module V, define its tensor algebra ⨁ᵣ≥₀V^⊗r with concatenation multiplication, and define Λ*(V) to be its quotient by the two-sided ideal generated by v⊗v for every v∈V. These relations are homogeneous, so the quotient is graded. A linear map V→A into an associative unital ℤ-algebra with square-zero values extends uniquely to an algebra homomorphism from this quotient: the tensor extension multiplies the images of the factors, and the stated squares kill the ideal.

For V=ℤⁿ with basis e₀,…,eₙ₋₁, the monomials e_I=e_i₁∧⋯∧e_iᵣ, i₁<⋯<iᵣ, form a basis. To prove this rather than infer it from a dimension count, the relation (eᵢ+eⱼ)²=0 gives eᵢeⱼ=−eⱼeᵢ; repeated indices give zero. Expanding and sorting therefore proves spanning. For independence, form the free group E on all subsets I, with multiplication E_I E_J=0 if I∩J≠∅, and otherwise

E_I E_J=(−1)^ν(I,J) E_(I∪J), ν(I,J)=#{(i,j)∈I×J:i>j}.

For pairwise disjoint I,J,K, both associativity signs count the same inversions between the three blocks; if any two blocks overlap, both associated products are zero. E_∅ is the unit. The linear combination ΣvᵢE_{ {i} } has square zero, since diagonal terms vanish and each off-diagonal pair cancels. The quotient's universal property gives a map Λ*(ℤⁿ)→E carrying e_I to the distinct basis vector E_I. This proves independence as well as the claimed grading. Its degree-r part Λʳ(ℤⁿ) is free on the r-subsets, including the empty subset at r=0 and no subsets at r>n.

**P036 — The induced algebra map (FREE).** Include αₙ(v) in degree one of H*(Tⁿ). This is a linear map with square-zero values by P034. P035 gives a unique ℤ-algebra homomorphism κₙ:Λ*(ℤⁿ)→H*(Tⁿ). It sends e_I to the cup monomial a_I=a_i₁∪⋯∪a_iᵣ. Since all images of the generators have degree one, a tensor of length r has image in degree r; thus κₙ is graded. The empty monomial maps to 1. This constructs the map before proving it is an isomorphism.

**P037 — The top cup period is +1 (FREE).** In Tʳ put ωᵣ=a₀∪⋯∪aᵣ₋₁, with ω₀=1. Then ⟨ωᵣ,uᵣ⟩=1. For r=0 evaluate 1 on the positive point. Under S×Tʳ≅Tʳ⁺¹, the class ωᵣ₊₁ is pr_S*e∪pr_T*ωᵣ, by the coordinate definitions and associativity; uᵣ₊₁ is l×uᵣ. The cohomological formula in P023 gives its period as ⟨e,l⟩⟨ωᵣ,uᵣ⟩=1. This induction fixes the orientation of every top class through the same positive loop and the same ordered cup product.

**P038 — Complete Kronecker matrix (FREE).** If I,J are increasing tuples of the same length r, then

⟨a_I,z_J⟩=1 if I=J, and 0 otherwise.

For I=J, the pullback of the j-th selected coordinate projection along ι_J is the j-th projection of Tʳ. By P013 and P005 the period is the one in P037. If I≠J, some coordinate in I is absent from J: otherwise equal finite cardinalities would give equal subsets and then equal increasing tuples. That projection composed with ι_J is constant at 0. Its degree-one pullback is zero, because it factors through a point, whose H¹ is zero by P019 and P030. Hence one factor of ι_J*a_I is zero, so the whole product and its period vanish. For r=0 there is only the empty tuple and the period is 1. No division, rational comparison, or finite-index argument occurs.

**P039 — Basis of cohomology (FREE).** All torus homology groups are free by P029, so P030 makes evaluation an isomorphism in every degree. For β∈Hʳ(Tⁿ), form the finite sum β′=Σ_|I|=r⟨β,z_I⟩a_I. P038 shows β′ and β evaluate equally on each basis element z_J. By linearity they agree on every homology class, and evaluation injectivity gives β′=β. If Σc_Ia_I=0, evaluation on z_J gives c_J=0. Thus the a_I are a basis. When r>n the sum is empty and evaluation has zero target, so β=0. This also treats n=0 without an implicit positivity assumption.

**P040 — Isomorphism in every degree and total degree (FREE).** The degree-r restriction κₙ,ᵣ sends the basis e_I of P035 to the basis a_I of P039, so is a linear isomorphism. In each finite-support sum take the inverse of its components; this gives a finite-support inverse of κₙ. The inverse preserves addition, multiplication, the unit and integer scalars: apply the injective map κₙ to each required equality and use that κₙ already preserves the operation. Hence κₙ is a graded ℤ-algebra isomorphism. For all v₁,…,vᵣ, multiplicativity of κₙ and P036 yield

inclusion_r(κₙ,ᵣ(v₁∧⋯∧vᵣ))=κₙ(v₁⋯vᵣ)=inclusion_1(αₙ(v₁))⋯inclusion_1(αₙ(vᵣ)).

The wedge is multilinear and alternating because it is taken in the exterior algebra; alternatively the same properties follow for cup products from P034 and associativity. The equation includes r=0, where both sides are the unit. Freeness and the binomial rank assertion of P001 now follow.

**P041 — Determinantal periods (FREE).** For arbitrary character vectors v₁,…,vᵣ and an increasing tuple J=(j₁,…,jᵣ), with ι_J as in P028, one has ι_J*αₙ(v_a)=Σ_{b=1}^r (v_a)_{j_b} a_{b−1} for 1≤a≤r, where a₀,…,aᵣ₋₁ are the coordinate classes of Tʳ. Expand the ordered cup product multilinearly. Terms with a repeated selected index vanish by P034. Each remaining term corresponds to a permutation σ of 1,…,r, with ordered coordinate factors a_{σ(1)−1},…,a_{σ(r)−1}; reordering these factors contributes sgn(σ). Applying P037 gives

⟨αₙ(v₁)∪⋯∪αₙ(vᵣ),z_J⟩=Σ_σ sgn(σ)∏ₐ(v_a)_j_(σ(a))=det((v_a)_j_b).

For r=0 this says 1=1. In particular P038 is the identity-minor case. There is no extra factorial: the permutation sum is the determinant itself.

**P042 — Naturality of the whole marked ring (FREE).** The two maps f_L*κₘ and κₙΛ*(Lᵗ) are ℤ-algebra homomorphisms from Λ*(ℤᵐ). By P033 they agree on every degree-one generator. By the uniqueness assertion in P035 they agree everywhere. Restriction to homogeneous components gives f_L*κₘ,ᵣ=κₙ,ᵣΛʳ(Lᵗ), including degree zero. The exterior map is contravariant with respect to the original period-lattice map, as required for cohomology.

**P043 — Affine maps and translations (FREE).** For a∈ℝᵐ define f_(L,a)(x)=Lx+[a]. The formula H(t,x)=Lx+[ta] is a continuous homotopy from f_L to f_(L,a), well-defined because the integer matrix descends through the quotient. P006 makes their cohomology pullbacks equal. P042 consequently holds for f_(L,a) as well. Any translation point of Tᵐ has a real lift, so the assertion applies to every affine torus map. Different lifts yield the same pullback equality; no canonical lift is asserted.

**P044 — Intrinsic character lattice (FREE).** For a finite-rank free lattice Λ, write T_Λ=(Λ⊗ℝ)/Λ and V=Hom(Λ,ℤ). Each ξ∈V defines a circle character χ_ξ, by extending ξ linearly over ℝ and reducing modulo ℤ. Choosing a lattice basis identifies this situation with P001 and gives κ_Λ:Λ*(V)≅H*(T_Λ). A different basis differs by an invertible integral matrix, and P042 says the two constructions agree under the induced identifications. Thus the marking is intrinsic. For L:Λ→Λ′ its cohomological action is the exterior algebra of ξ↦ξ∘L. An unqualified identification of the period lattice with its dual would conceal this variance and is not used.

**P045 — Relation to the Pontryagin description (FREE).** On an additive topological group G define the product of a degree-one class x with a degree-q class y by x⋆y=μ*(x×y), where μ is addition. For an increasing coordinate tuple J in Tⁿ, the class z_J is the right-associated product of its positive coordinate-loop classes. To see this, split off its first coordinate. Addition after the product of the first-coordinate circle inclusion and the remaining subtorus inclusion is exactly the full coordinate-subtorus map. Naturality of the edge cross product and the defining recursion for uᵣ give the claim by induction. At length zero use the point class; at length one use the loop itself. No arbitrary-degree associativity theorem for homological cross products is needed because the association is fixed throughout. In particular the degree-two and degree-three coordinate Pontryagin products have exactly the dual cup classes furnished by P038. Multilinearity then gives determinant pairings between arbitrary character vectors and products of arbitrary period vectors: the matrix entry is their integer pairing. This follows by expanding the period vectors in the coordinate-loop basis, applying the same naturality to the torus map with those columns, and applying P041.

**P046 — Four dimensions and the actual logical extent (FREE).** At n=4, the cohomological bases in degrees 0,1,2,3,4 are respectively

1; a₀,a₁,a₂,a₃; a₀a₁,a₀a₂,a₀a₃,a₁a₂,a₁a₃,a₂a₃; a₀a₁a₂,a₀a₁a₃,a₀a₂a₃,a₁a₂a₃; a₀a₁a₂a₃.

Their ranks are 1,4,6,4,1; higher groups vanish. This basis is ordered lexicographically for display, independent of any recursive enumeration. All products follow from square-zero generators and anticommutation, and all periods are fixed by P038. To obtain this case alone, P023 is needed only in right degrees 0,1,2,3, with P028–P030 supplying the groups and higher vanishing. Knowing additive exterior identifications only in degrees two and three would not by itself supply the top cup period, the unit, or the all-space ring. The proof of P023 for arbitrary q is uniform, so restricting the theorem to four dimensions saves little mathematics. No quotient of T⁴, characteristic class, or finite-group invariant calculation is a conclusion here.

**P047 — Source identification and completeness (FREE).** The torus example in Hatcher is **Example 3.16**, obtained there from **Theorem 3.15** (the cohomological cross product is a ring isomorphism for CW factors when each cohomology group of the second factor is finite free). “Theorem 3.16” is a numbering error for this reference. The UCT comparison, Leibniz rule, naturality and graded sign have the reference locations Theorem 3.2, Lemma 3.6, Proposition 3.10 and Theorem 3.11. See [Hatcher, Chapter 3, §§3.1–3.2](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf). The proof above derives the needed conclusions directly; Theorem 3.15 is an alternative route, not an additional hypothesis. Bredon and Fulton are not needed.

The abbreviated product-cell argument omits three mathematical bridges: zero differentials determine additive groups but do not compute singular cup products; a sign interchange only yields twice an odd square equal to zero; and neither fact fixes the positive integral generator or rules out a proper finite-index lattice of products. Here P023 and P037–P039 supply the integral cup periods, P031 and P034 supply the squares, and P026 and P031 fix the positive generator. P007–P017 supply the cup ring on arbitrary spaces. All requested assertions therefore follow from the explicitly stated FREE background; no construction-specific hypothesis or unresolved mathematical lemma remains in this ordinary proof.
