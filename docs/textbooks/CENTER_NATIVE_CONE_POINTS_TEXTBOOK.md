# Integral cohomology at the finite cone points — accepted canonical ordinary mathematical proof

Model: Codex (GPT-6). Reasoning effort: xhigh.

2026-10-20. Accepted after independent ordinary mathematical review, whose verdict is **ACCEPT WITH LISTED CORRECTIONS**, with all nine numbered corrections incorporated.

Original draft: `CENTER_NATIVE_CONE_POINTS_TEXTBOOK_DRAFT.md`, SHA-256
`33818a8a8d87d65734f085e3c981e4528663cdd92640458a70f4cdbb872f4aa4`.
Independent review: `CENTER_NATIVE_CONE_POINTS_TEXTBOOK_REVIEW.md`, SHA-256
`85f5998acc5c2cd3343ff2238c59bf7fc0249991937b7a307e952aec5eb39fdd`.

Corrections incorporated:

1. P001a and P043: identify the paper passage, closed-family projection for arbitrary framing, exact consumer, coefficient convention and finite-point scope.
2. P009: distinguish Hatcher's homological mapping-torus example from the cochain and unrolling arguments proved here.
3. P013: require a principal G-cover for the deck-group norm identity; the first transfer identity needs only constant positive finite degree.
4. P015: cite Milnor–Stasheff Problem 14-B and expand the degree-two consequence of the Wu formula.
5. P021a–P021b: prove coinduced-module acyclicity for an arbitrary projective resolution and both directions of the total-complex comparison.
6. P024a–P024b: give explicit circle chain maps J,K and chain homotopy H, and use their duals to identify the actual unrolling pullback when d is nonzero.
7. P043–P044a: state faithful orientation-preserving hyperbolic action, effective rotations, precisely invariant normal discs, and all separation and manifold hypotheses.
8. P045–P045c: distinguish the sheaf neighborhood-colimit formula, natural sheaf/singular comparison, and cofinal criterion; correct the Stacks, Sella and Bredon references.
9. P003–P005, P010–P012, P014, P016–P017a, P040–P040a and P043–P046: separate reusable FREE lemmas from their CHARGED substitutions; P001 fixes the convention.

Rejected corrections: **none**.

The original paragraphs P001–P048 retain their labels; expansions have sub-labels. The original draft follows with these corrections and their explicit general statements. Its historical draft status is superseded by this acceptance header. The numerical matrices, cocycles, full image table and line-intersection table are unchanged. This accepts ordinary mathematics only; it does not certify a formal implementation. The draft and review remain unchanged.

## Stage-5 return additions — accepted after delta review

2026-10-20. The twenty additions below are now **accepted with corrections 1–6 incorporated**, following the independent verdict **ACCEPT WITH LISTED CORRECTIONS** in `CENTER_NATIVE_CONE_POINTS_TEXTBOOK_REVIEW_2.md`, SHA-256 `2233dd9a9404db81e6a3d59306e6a367411ab8b5f744efc726dbecdec316a88f`.

The reviewed textbook SHA-256 was `3b968cfff9b45536760bea60bbfd5e507b58c98f66e8fe73b2709cc67e4210e2`; the reviewed decomposition SHA-256 was `2760acf3ef96a65f6ca713fcf88cfaf4920e55a0afa448ed477ec88ed651a688`. The frozen accepted base remains SHA-256 `b630cddbc6c204ca4600948fe3142fd283a7816ff429c0a20145a135d74bc3ce`, byte for byte. Only these twenty additions and this block have changed in the textbook. Their original source ledger is `CENTER_NATIVE_CONE_POINTS_LEDGER.md`, SHA-256 `6e7533f60e06c5024b3d124ae7e7ac297ed6c14e8e218be273e28c9a40309370`.

Corrections incorporated:

1. P004a and P048a: add the coordinate-subtorus period identity, identify the actual regular evaluation with the existing integer coordinate, and prove its punctured-disc restriction equation.
2. P015a: state paracompact Hausdorff (or numerable-bundle) classification hypotheses and justify tensor, dual and determinant Chern normalizations.
3. P029a and P043c: separate the FREE radial-parametrization and free-product-centralizer theorems from their CHARGED substitutions.
4. P040b: require trivial coarse-cell stabilizers, transport orientations, and verify the resulting refined quotient square.
5. P045e: prove coefficient-copy naturality in a fixed common universe, without claiming an equivalence of entire coefficient categories across universes.
6. P025a and P029a: construct the algebraic cone independently of cellular hypotheses and construct the cube realization before its circle product; remove the corresponding narrower decomposition edges.

Rejected corrections: **none**. This acceptance concerns ordinary mathematics and its corrected decomposition; it does not certify new typed elaboration or proof implementation.

Accepted additions:

- P002a: Actual action and orbit-map notation.
- P004a: Coordinate homeomorphisms and the marked ring.
- P009a: Exact manifold maps used by the first proof.
- P010a: Canonical presentation, abelianization and Hurewicz maps.
- P012a: Cellular Euler characteristic and homology rank.
- P015a: Complex structures, characteristic classes and their normalization.
- P020a: Cellular maps and the comparison square.
- P021c: Inversion between the two coinduced conventions.
- P022a: Coefficient recurrence and signed norm blocks.
- P024c: Named prism comparison maps.
- P025a: Maps and a specified splitting of the exact sequence.
- P029a: Literal attaching maps for the polyhedral quotient.
- P040b: The subdivision chain map and its quotient square.
- P043b: Literal finite fibres and the closed-family square.
- P044b: Quotient contraction constructors and shrinking squares.
- P045d: Arbitrary-map sheaf restriction and degree-zero normalization.
- P045e: Full naturality and coefficient normalization of the comparison.
- P046a: The actual nearby-unit map and its image.
- P048a: Finite extension subgroups in regular-section coordinates.
- P043c: Verification of the specified stabilizers.

### Stage-6 return R2 — addition accepted after delta review

2026-10-20. **P003a — The orientation of T⁴ and of Sᵢ** is now **accepted with corrections 1–2 incorporated**, following the independent verdict **ACCEPT WITH LISTED CORRECTIONS** in `CENTER_NATIVE_CONE_POINTS_TEXTBOOK_REVIEW_3.md`, SHA-256 `21beb678b67c2ac4701a1d7d9ad0babb7345ee446f6a7d8f87ac35c781b8f9e0`. This review concerns only P003a, its nineteen nodes N03fa–N03fs and their connection to retained N03f. The twenty additions accepted above retain their acceptance unchanged.

The reviewed textbook SHA-256 was `7ee27d0209e0f5769287beaa65c2af57dd9dee7d6a55423fbe3b6e33fcaf8444`; the reviewed decomposition SHA-256 was `07a6030ae4c54e3b111681aa0bc543342dc85578588883ad01ec226d2e83cd13`. The addition answers `Center/reports/native/CONE-POINTS-STAGE6.md`, return R2, boundary B018, at branch commit `75930f3bca77786819d804379750543b72308c51`.

Corrections incorporated:

1. P003a(iv) and N03fi: name and state the real orthogonal canonical-form theorem (Theorem 11.4.5, p. 326), register it as a FREE standard input, and give the resulting explicit two-rotation path Q_t. The symmetric spectral theorem used to construct P is distinguished as Theorem 11.4.3.
2. N03fb and its received output in N03fc: rename the bound homology class from c to a, so c remains the ball centre and the compatibility predicate is well formed. The textbook's compatible-class construction is unchanged.

Rejected corrections: **none**. The complete accepted textbook before P003a was inserted has SHA-256 `2e009a8276e78df067317bdedfa5ca6a3ef51ce85f055a3396a7fb0a370ba37d`; deleting this notice and P003a recovers those exact bytes. No earlier accepted paragraph or header has changed. The decomposition retains 475 nodes and all predecessor edges. This acceptance concerns ordinary mathematics; no new typed elaboration or proof implementation is certified. No Lean command or project build was run.

# Integral cohomology and specialization at the two finite cone points

**P001 — Scope and conventions [CHARGED definitions; FREE conventions].** All cohomology is singular cohomology with integral coefficients unless another coefficient ring or the subscript sh for sheaf cohomology is displayed. A paragraph containing a reusable general statement and its particular substitution is labeled FREE lemma / CHARGED application. FREE means independent of the chosen affine data; CHARGED means the chosen data or verification of their particular hypotheses. Products of cohomology classes mean cup products. A lattice means a finitely generated free abelian group. The index of a subgroup L in a lattice K means |K/L|. Matrices act on column vectors. Exterior bases are ordered lexicographically. We prove the full integral assertions about the two specified affine quotients, by two independent arguments for torsion-freeness and the index table. We also identify the local higher-direct-image stalk and its nearby restriction. The cellular argument includes actual finite cell structures, their integer differentials, their cyclic actions, and representative cocycles; its comparison with the periodic resolution is stated separately.

**P001a — Paper passage, projection and precise conclusion [CHARGED scope; FREE coefficient convention].** This text expands “The two finite specializations” in `S6-three-steps-V8.tex`, Lemma `lem:finite-specialization` and Remark `rem:finite-cellular` (paper lines 1172–1319), together with the local interpretation of the finite caps in equation `eq:finite-cap`. For the local assertions let f=f_ℓ:X_ℓ→S² be the projection of the closed family, for arbitrary integral cusp framing ℓ. Near either finite point it is the projection of the affine quotient of the upper half-plane times the torus. The cusp attachment leaves these neighborhoods unchanged. The result supplies the two finite-point contributions to steps (ii) and (iii) of `Center/reports/native/ITEM-29.md`. The eventual zero-framing assertion is named `Center.Native.Placeholders.sections`: it gives integral rank-one coordinates on H⁰(S²,Rᵇf₀*ℤ), b=1,2,3. For precise identification only, its recorded field type is `∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ`. We establish the stalk identifications, their injective restriction to nearby torus cohomology, and the local extension conditions P042. Simultaneously these two finite-point conditions admit 12ℤγ, 2ℤq and 2ℤ(γuw). The cusp condition and gluing of global sections are separate inputs; this text alone does not prove the entire named assertion. Coefficients are the ordinary constant integer group; the consumer's `IntCoeff = ULift ℤ` is its canonical isomorphic copy, not an extra coefficient hypothesis. All spaces, groups and neighborhood indexing collections here are sets; no additional smallness hypothesis is needed.

**P002 — Fixed data [CHARGED].** Put Λ=ℤ⁴ with ordered basis (eγ,eu,ew,eδ), V=Hom(Λ,ℤ) with dual basis (γ,u,w,δ), and T=ℝ⁴/Λ. The matrices and vectors are

    A₁ = [ 1  0  0  0 ]       A₂ = [ 1  0  0  0 ]
         [ 6  0  1  0 ]            [ 0  0 -1  0 ]
         [-6 -1 -1  0 ]            [-6  1  0  0 ]
         [-2  1  0  1 ]            [ 3  0  1  1 ],
    v₁=(1,2,-4,0),  v₂=(-1,-3,3,0),  m₁=3,  m₂=4.

Let gᵢ[x]=[Aᵢx+vᵢ/mᵢ], let Sᵢ=T/⟨gᵢ⟩, and let πᵢ:T→Sᵢ be the quotient. Set σ₁=1, σ₂=−1, so γ(vᵢ)=σᵢ. Direct multiplication gives Aᵢvᵢ=vᵢ, Aᵢ^{mᵢ}=I, det Aᵢ=1, and γAᵢ=γ. The cohomology action of gᵢ is Aᵢᵗ; the paper uses its inverse Tᵢ=(Aᵢ⁻¹)ᵗ. Their fixed subgroups agree in every exterior degree. No change of invariant lattice is involved in this convention.

**P002a — Actual action and orbit-map notation [CHARGED; Stage-5 addition accepted after delta review].** For i∈{1,2} let C_i=ℤ/mᵢℤ, written additively, act on the literal torus T by ρᵢ([k])([x])=[Aᵢᵏx+(k/mᵢ)vᵢ]. The formula is independent of k modulo mᵢ because Aᵢ^{mᵢ}=I and adding vᵢ is a lattice translation. The identity and composition laws follow from Aᵢvᵢ=vᵢ. Define Sᵢ to be the orbit space of this specified action and πᵢ([x])=[[x]] its continuous quotient map. Thus πᵢρᵢ(c)=πᵢ for every c∈C_i. These are constructions of maps, not new choices of spaces isomorphic to the fibres. The identification with a literal fibre of f_ℓ is the map φ_{ℓ,i} of P043b, proved there; it is a homeomorphism, not a definitional equality between two different quotient presentations.

**P003 — Freeness and topology [FREE lemma / CHARGED application].** Iteration gives gᵢᵏ[x]=[Aᵢᵏx+(k/mᵢ)vᵢ]. If this equals [x], application of γ modulo ℤ gives kσᵢ/mᵢ=0 modulo ℤ. For 0<k<mᵢ this is impossible. Thus the action is free and πᵢ is an mᵢ-sheeted covering. A finite free action on a Hausdorff manifold has disjoint small translates around every point: intersect finitely many separating neighborhoods of the point and its translates. The quotient restrictions on these neighborhoods give manifold charts. Consequently Sᵢ is connected, compact, smooth, oriented, and four-dimensional, with the orientation for which πᵢ preserves orientation. Later explicit finite cell decompositions also prove finite generation of its homology and vanishing above degree four without a triangulation theorem.

**P003a — The orientation of T⁴ and of Sᵢ [FREE lemmas / CHARGED application; Stage-6 return R2 addition accepted after delta review].** We supply the local-homology meaning and proof of P003's orientation assertion. All homology in this paragraph has coefficients ℤ. The reusable assertions in (i)–(v) are independent of Aᵢ,vᵢ,mᵢ; their substitution in (vi) is CHARGED.

(i) **Local homology and its normalization.** For a T₁ space X, a subset K⊂X and n≥0 write H_n(X∣K)=H_n(X,X∖K). For K′⊂K let res_{K,K′}:H_n(X∣K)→H_n(X∣K′) be induced by the identity on X. An orientation of a Hausdorff n-manifold X without boundary is a family of isomorphisms θ_X(x):ℤ→H_n(X∣{x}), such that every x has an open neighborhood U and c_U∈H_n(X∣U) with res_{U,{y}}c_U=θ_X(y)(1) for every y∈U. This is the local-generator definition in Hatcher, §3.3, pp. 233–234; using open neighborhoods carrying a compatible class gives the same definition as using chart balls, by restriction to a smaller chart ball. [Hatcher, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf).

Put E=ℝ⁴ with its ordered coordinates (γ,u,w,δ) and Euclidean norm, and write S³={u∈E:‖u‖=1}. The identity-on-coordinates map ι between this Euclidean presentation and the product coordinate presentation is a linear homeomorphism: the inequalities ‖z‖∞≤‖z‖₂≤2‖z‖∞ prove continuity in both directions. Maps on relative homology along ι and ι⁻¹ are inverse by functoriality, so this identification transports every specified pair map and generator below, not just the underlying groups. Fix the positive coordinate generator σ∈H₃(S³) as follows, without presupposing an orientation theorem for manifolds. Let a₀=(−1,−1,−1,−1) and a_j=e_j for 1≤j≤4. Radially project the boundary of the simplex [a₀,a₁,a₂,a₃,a₄] to S³, and take the image of the singular cycle Σ_{j=0}⁴(−1)^j[a₀,…,â_j,…,a₄]. The origin is its interior barycentre, so every ray meets its boundary once; radial projection is a homeomorphism. In the simplicial boundary complex each two-face is shared by two three-faces, so the cycle equation forces their coefficients to have the displayed alternating signs. Any two three-faces share a two-face; hence one coefficient determines them all, and there are no four-simplices. Thus this cycle generates H₃, also in singular homology by the simplicial–singular comparison (Hatcher, Theorem 2.27). The coordinate determinant of the ordered simplex is det(I+11ᵗ)=5>0; this fixes the positive coordinate sign. Equivalently any specified generator could be used throughout, reversing all orientations together if its sign were reversed.

For x∈E define r_x:E∖{x}→S³ by r_x(z)=(z−x)/‖z−x‖. Its inverse up to homotopy is u↦x+u: the homotopy z↦x+((1−t)+t/‖z−x‖)(z−x) stays outside x and retracts onto that sphere. The connecting homomorphism ∂_x:H₄(E∣{x})→H₃(E∖{x}) is an isomorphism since E is contractible. We use the chain convention ∂[c]=[∂c]. Define

    Ψ_x=(r_x)_* ∂_x : H₄(E∣{x}) → H₃(S³),
    θ_E(x)(k)=Ψ_x⁻¹(kσ),  k∈ℤ.

These are specified isomorphisms, not merely assertions that the groups are cyclic. Sphere homology and homotopy invariance used here are Hatcher, Corollary 2.14 and Theorem 2.10. We also use the natural long exact sequence of a pair, relative homotopy invariance (Proposition 2.19: a homotopy through maps of a fixed pair induces equal homology maps), and excision (Theorem 2.20: deleting Z⊂A with cl Z⊂int A induces H_*(X∖Z,A∖Z)≅H_*(X,A)). [Hatcher, Chapter 2](https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf).

(ii) **Compatibility and translations.** For c∈E and R>0 put U=B(c,R). The map j_{c,R}:S³→E∖U, u↦c+Ru, is a homotopy equivalence, by radial retraction onto the boundary sphere. Define

    c_{c,R}=∂_U⁻¹ (j_{c,R})_*σ ∈ H₄(E∣U).

Here ∂_U is again an isomorphism because E is contractible. If y∈U, naturality of the connecting homomorphism identifies Ψ_y res_{U,{y}}c_{c,R} with the image of σ under u↦(c−y+Ru)/‖c−y+Ru‖. This sphere map is homotopic to the identity by

    (t,u) ↦ ((1−t)(c−y)+Ru)/‖(1−t)(c−y)+Ru‖.

The denominator never vanishes, since ‖(1−t)(c−y)‖≤‖c−y‖<R. Consequently res_{U,{y}}c_{c,R}=θ_E(y)(1). This proves compatibility and defines the orientation o_E with local generator θ_E. For τ_a(z)=z+a, the equality r_{x+a}τ_a=r_x on the punctured spaces and naturality of ∂ give

    (τ_a)_* θ_E(x)(k)=θ_E(x+a)(k)  for every a,x∈E and k∈ℤ.

In particular the entire integer translation group preserves o_E. No comparison of homotopies with different fixed punctures is implicit in this equation.

(iii) **Local maps and descent for arbitrary deck groups.** Let p:X→Y be a covering between T₁ spaces, x∈X, and n≥0. Choose an open sheet V containing x, with p|V a homeomorphism onto the open set pV. Define the local isomorphism

    ℓ_{p,x}:H_n(X∣{x}) → H_n(Y∣{p x})
           =(p|V)_* (incl_V)_*⁻¹.

Both groups involving V use the puncture x; the map p|V is considered as a map into Y. The inverse exists by excision: X∖V is closed and lies in the open set X∖{x}. The same argument for pV⊂Y makes the composite an isomorphism. If two sheets are chosen, their intersection is an open neighborhood of x and restriction to it commutes with both maps, so the formula is independent of the sheet. The notation ℓ refers to this excised map; in general p itself is not a map (X,X∖{x})→(Y,Y∖{p x}).

If F:X→X and H:Y→Y are homeomorphisms with pF=Hp, functoriality on the sheet F(V), together with the two excision isomorphisms, gives the equality of homomorphisms

    ℓ_{p,Fx} F_* = H_* ℓ_{p,x}.                                      (O1)

Indeed p|F(V) composed with F|V equals H composed with p|V, and incl_{F(V)} composed with F|V equals F composed with incl_V; applying homology and cancelling the inclusion isomorphisms proves (O1).

Now assume X,Y are Hausdorff n-manifolds without boundary, p is surjective, Γ is any group acting by homeomorphisms ρ(g) of X, pρ(g)=p, and each fibre is one Γ-orbit. Suppose an orientation o_X, with local generators θ_X, satisfies ρ(g)_*θ_X(x)(k)=θ_X(ρ(g)x)(k) for all g,x,k. There is no finiteness assumption on Γ. Choose a set-theoretic section s:Y→X of the surjection p and initially define θ_Y(y)(k)=ℓ_{p,s(y)}θ_X(s(y))(k). Equivalently the same formula may use any x with p x=y, as follows. If x′=ρ(g)x, (O1), with H=id_Y, proves equality of the two values. Thus the definition is independent of the chosen lift and of the section. Each θ_Y(y) is an isomorphism.

To prove compatibility, take a local compatible class c∈H_n(X∣U) near x and a sheet V at x. Choose a compact closed neighborhood K of x contained in U∩V. Such K is the image of a sufficiently small closed ball in a chart contained in U∩V; it is compact, and closed because X is Hausdorff. Put W=p(int K), an open neighborhood of p x. Form the following composite and apply it to c:

    H_n(X∣U) → H_n(X∣K) ←≅ H_n(V,V∖K)
             → H_n(Y∣pK) → H_n(Y∣W).                              (O2)

The first and last arrows are restrictions. The reversed arrow is inclusion and is an excision isomorphism because K⊂V is closed. The middle forward arrow is induced by p|V: if z∈V∖K then pz∉pK, by injectivity on V. Thus every arrow displayed is defined. If y=pw with w∈int K, restriction of (O2) to H_n(Y∣{y}) equals ℓ_{p,w} res_{U,{w}}c, by functoriality of the inclusions and of p|V. This is θ_Y(y)(1). Hence θ_Y is an orientation, denoted Desc(p,ρ,o_X), and its specified local-generator equation is

    Desc(p,ρ,o_X)(p x)(k)=ℓ_{p,x}θ_X(x)(k).                         (O3)

It is uniquely determined by (O3), since p is surjective. The proof applies to infinite deck groups as well as finite ones. Its finite free quotient case is exactly the invariant-orientation descent used in P003.

(iv) **The local degree of an affine map.** Let A:E→E be an invertible real linear map and b∈E. Put F(z)=Az+b and s_A:S³→S³, s_A(u)=Au/‖Au‖. For the linear map at the origin the square of connecting and radial maps commutes:

    Ψ₀ A_* = (s_A)_* Ψ₀ : H₄(E∣{0}) → H₃(S³).                    (O4)

This follows from naturality of ∂ and the pointwise equality r₀A=s_A r₀ on E∖{0}; no comparison isomorphism without this square is being used.

If det A>0 then (s_A)_* is the identity. Here is a direct verification of the needed degree statement. Write A=QP, where P is the positive square root of the positive definite symmetric matrix AᵗA and Q=AP⁻¹ is orthogonal with determinant one. The real symmetric spectral theorem constructs P by diagonalizing AᵗA and taking the positive square roots of its eigenvalues. Apply the real orthogonal canonical-form theorem: for every real orthogonal matrix Q there is an orthogonal matrix B such that BᵗQB is block diagonal, with blocks +1, −1, and planar rotations R(α)=[[cos α,−sin α],[sin α,cos α]]. This is [Spectral Theorems in Euclidean and Hermitian Spaces, Theorem 11.4.5, p. 326](https://www.cis.upenn.edu/~cis6100/geombchap11.pdf); the real symmetric spectral theorem used above is Theorem 11.4.3, p. 325. Here QᵗQ=I because P²=AᵗA, and det Q=det A/det P=1. Thus the number of −1 blocks is even; pair them as R(π). In dimension four the remaining +1 blocks also occur in an even number and can be paired as R(0). Consequently Q=B diag(R(α₁),R(α₂))Bᵗ, and Q_t=B diag(R((1−t)α₁),R((1−t)α₂))Bᵗ is a continuous path in SO(4) from Q to I. The matrices P_t=(1−t)P+tI are positive definite. Thus A_t=Q_tP_t is a path of invertible matrices from A to I, and A_tu/‖A_tu‖ is a homotopy from s_A to id. Homotopy invariance proves the assertion. This is the positive-determinant case of the sphere-degree rule; degree means the multiplier on H₃(S³), as in Hatcher §2.2, pp. 134–135, and the preceding argument proves the particular rule used here.

For the affine part use the straight-line family F_t(z)=Az+tb, 0≤t≤1. Its target puncture is F_t(x). After translating source and target to the origin the equality

    τ_{−F_t(x)} F_t τ_x(z)=Az                                      (O5)

holds for every t,z. Thus the recentered family is a constant homotopy of the fixed pair (E,E∖{0}); relative homotopy invariance applies to this family. The uncentered F_t is not asserted to be a homotopy into a pair with fixed target puncture. At t=1, functoriality, (O4), and the translation identity in (ii) now give, for det A>0,

    F_* θ_E(x)(k)=θ_E(Fx)(k)  for every x∈E and k∈ℤ.               (O6)

More explicitly, conjugating F_* by the relative maps of τ_x and τ_{−Fx} gives A_*, and conjugating A_* by Ψ₀ gives the identity; the displayed formula follows by applying this to kσ. Therefore the local degree of F, relative to these local generators, is +1. In particular this holds when det A=1.

(v) **The infinite lattice covering and the torus orientation.** Let Λ=ℤ⁴ act on E by τ_λ, and let q:E→T=E/Λ=(ℝ/ℤ)⁴ be q(x)=([x₁],…,[x₄]). The equality q(x)=q(y) is equivalent to x−y∈Λ, so the fibres are exactly the translation orbits. The quotient topology makes q open, since the inverse image of q(U) for an open U is the open union ⋃_{λ∈Λ}(U+λ). If V=x+(−ε,ε)⁴ with 0<ε<1/2, its distinct integer translates are disjoint: an integer vector with every coordinate of magnitude less than 2ε<1 must vanish. Therefore q⁻¹(qV) is the disjoint union of these translates, and q on each is a homeomorphism onto qV. This proves that q is a surjective principal Λ-cover. The product-circle topology is Hausdorff and second countable: the map [t]↦exp(2πit) is a continuous bijection from ℝ/ℤ to the unit circle, and its inverse is continuous because the source is the compact image of [0,1] and the target is Hausdorff. These sheet charts give T its smooth four-manifold structure, with chart transitions integer translations.

Apply (iii) to q, the translation action and o_E from (ii), obtaining the specified orientation o_T=Desc(q,τ,o_E). Write θ_T for its local generators. Equation (O3) reads

    θ_T(qx)(k)=ℓ_{q,x}θ_E(x)(k).                                  (O7)

This supplies both the orientation of T and the orientation-preserving local map for the infinite cover. It uses no theorem whose group is required to be finite.

(vi) **The two finite affine quotients.** For the data of P002 put Fᵢ(x)=Aᵢx+vᵢ/mᵢ. The integer matrix Aᵢ has determinant one, hence is invertible over ℝ and preserves Λ bijectively. Consequently it induces the given torus homeomorphism gᵢ, with the literal square

    q Fᵢ = gᵢ q.                                                  (O8)

Apply (O1) to this square and use (O6) and (O7). For t=qx, all k∈ℤ, one obtains

    (gᵢ)_* θ_T(t)(k)
      = ℓ_{q,Fᵢx}(Fᵢ)_*θ_E(x)(k)
      = ℓ_{q,Fᵢx}θ_E(Fᵢx)(k)
      = θ_T(gᵢt)(k).                                             (O9)

Every t has such a lift x. For a power gᵢʲ, induction on j and functoriality give the same equation. Every element of C_{mᵢ} is represented by an integer j with 0≤j<mᵢ, so the entire specified action ρᵢ preserves o_T, independently of the representative because ρᵢ is already a group action. P003's freeness and its manifold and covering constructions therefore satisfy all the hypotheses of the finite case of (iii). Define o_{Sᵢ} to be that finite quotient orientation, using o_T and the proved action invariance. Its local generators satisfy the specific equation

    θ_{Sᵢ}(πᵢt)(k)=ℓ_{πᵢ,t}θ_T(t)(k)  for all t∈T, k∈ℤ.         (O10)

Thus both torus and quotient are oriented in the local-homology sense, and πᵢ preserves the chosen orientation. The determinant condition alone in P003 was insufficient as an explicit construction; (i)–(vi) supply the Euclidean compatibility, infinite descent, sphere-to-local comparison and finite descent required for that assertion.

**P004 — A useful integral splitting [FREE lemma / CHARGED application].** The general construction is as follows. Let Λ be a lattice, A an automorphism with Aᵐ=I for m>0, v∈Λ fixed by A, and γ:Λ→ℤ an A-invariant character with γ(v)=σ∈{1,−1}. Then Λ=ℤv⊕ker γ, since λ=σγ(λ)v+(λ−σγ(λ)v) uniquely. In coordinates t=−σγ the affine map [x]↦[Ax+v/m] is (t,y)↦(t−1/m,By), with B=A|ker γ. The quotient is the mapping torus with gluing (1,y)∼(0,By), through [t,y]↦[mt,y]. Indeed the equality [r+1,y]=[r,By] makes this map invariant under the affine generator; conversely equality in the mapping torus differs by such a generator, and the map and its local inverse are continuous quotient maps. This proves the general splitting and identifies the covering. For the specified data put K=ker γ=⟨eu,ew,eδ⟩. Since γ(vᵢ)=±1, Λ=ℤvᵢ⊕K. On K the two matrices are

    B₁=[ 0  1  0 ]       B₂=[ 0 -1  0 ]
       [-1 -1  0 ]          [ 1  0  0 ]
       [ 1  0  1 ],         [ 0  1  1 ].

Use the circle coordinate tᵢ=−σᵢγ and the following three characters annihilating vᵢ:

    α₁=u−2γ, β₁=w+4γ, z₁=δ;
    α₂=u−3γ, β₂=w+3γ, z₂=δ.

Thus T≅(ℝ/ℤ)×Y, where Y=Kℝ/K, and gᵢ acts by (t,y)↦(t−1/mᵢ,Bᵢy). Write M_B=([0,1]×Y)/((1,y)∼(0,By)). The map (t,y)↦[mᵢt,y] identifies Sᵢ with M_{Bᵢ}: the equivalence in its target is exactly the equivalence generated by gᵢ in its source. It identifies πᵢ with the usual mᵢ-fold unrolling of this mapping torus. In particular its universal covering space is ℝ⁴. The sign in tᵢ is fixed here so that the mapping-torus gluing and the cochain formulas below use Bᵢ, rather than Bᵢ⁻¹.

**P004a — Coordinate homeomorphisms and the marked ring [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** In the general data of P004 the linear map ψ:Λ→ℤ×ker γ is ψ(λ)=(σγ(λ),λ−σγ(λ)v), with inverse (n,k)↦nv+k. Each composite is the identity because γ(v)=σ and σ²=1. On real quotients use Ψ:T→(ℝ/ℤ)×Y, Ψ([x])=([−σγ(x)],[x−σγ(x)v]); its inverse is ([t],[y])↦[−tv+y]. Its conjugacy equation is ΨgΨ⁻¹(t,y)=(t−1/m,By). Let u_m(t,y)=[mt,y]∈M_B and let Φ:S→M_B be Φ(π(x))=u_m(Ψ(x)). The conjugacy makes this well defined; equality of two target representatives is precisely an orbit relation, so Φ is bijective. It is a homeomorphism by the quotient topology (or compactness and Hausdorffness). The specific covering square is Φ∘π=u_m∘Ψ.

For a rank-d lattice Λ write κ_Λ:∧*Λ*→H*(Λℝ/Λ;ℤ) for the graded-ring map sending ξ to χ_ξ*e, where χ_ξ([x])=[ξ(x)]∈ℝ/ℤ and e evaluates to 1 on its positively oriented circle. P005's product-cell computation proves κ_Λ is an isomorphism. If L:Λ→Λ′ is integral, naturality of the circle characters and cup product gives T_L*κ_{Λ′}=κ_Λ∧*L*. It suffices to check this on each degree-one generator, where both sides equal χ_{ξL}*e; the exterior algebra is generated by these elements. An affine translation is homotopic to the identity by [x]↦[x+sa], so the same action formula holds for an affine torus map with linear part L. Every marked form in P005 denotes its image under this one κ_Λ; no unrelated additive coordinate equivalence is substituted.

In the specific three-dimensional K-coordinates the degree-zero exterior action is the one-by-one identity. The degree-three action is multiplication by det Bᵢ=1, computed from either matrix in P004. Thus these two endpoint action matrices are also literally (1), with ordered bases 1 and αᵢβᵢzᵢ respectively.

Fix an ordered basis (e₁,…,e_d) of Λ, with dual characters (ξ₁,…,ξ_d). For 0≤r≤d and an increasing r-tuple J=(j₁,…,j_r), let ι_J:(ℝ/ℤ)^r→T send ([t₁],…,[t_r]) to [Σ_a t_a e_{j_a}], and put z_J=(ι_J)_*[(ℝ/ℤ)^r], with the positive product orientation in that order. Write ξ_I=ξ_{i₁}∧⋯∧ξ_{i_r} for another increasing r-tuple I. Then

    ⟨κ_Λ(ξ_I),z_J⟩=δ_{I,J}.

For r=0 this is the evaluation of 1 on the point class. For r>0 restriction to the J-subtorus kills every coordinate character outside J. When I=J the restricted cup product is the ordered product of the positive circle generators, whose evaluation on the product fundamental class is one. This proves the identity. The product-circle cellular computation identifies the z_J with the coordinate homology basis; hence UCT evaluation identifies κ_Λ with its dual basis. Thus the cup marking equals the existing homology-dual marking. Postcomposing evaluations by the specified coefficient-copy isomorphism preserves this comparison, as in P045e.

**P005 — Marked classes [FREE lemma / CHARGED application].** Define

    η₁=2u+w+3δ=2α₁+β₁+3z₁,
    η₂=u+w+2δ=α₂+β₂+2z₂,
    aᵢ=αᵢβᵢ, θᵢ=αᵢβᵢzᵢ,
    q=uw+6γδ, h=γuw, vol=γuwδ,
    ζ₁=−uwδ+2γwδ+4γuδ,
    ζ₂=−uwδ+3γwδ+3γuδ.

Expansion, using anticommutativity, gives

    a₁=q−2γη₁, a₂=q−3γη₂, θᵢ=−ζᵢ,
    γaᵢ=h, γθᵢ=vol, tᵢ=−σᵢγ.

The ordinary cohomology ring of a product of circles is the exterior algebra on its coordinate characters. One proof uses the product cell structure, with one vertex and one edge per circle, and the product diagonal: all differentials vanish, the coordinate characters generate, their squares vanish, and interchanging two factors changes the sign of their degree-one product. This also fixes the marking and orientation used here.

**P006 — Exterior matrices on K [CHARGED].** In bases (α,β,z), (αβ,αz,βz), (αβz), the pullbacks Cᵢʳ=∧ʳBᵢᵗ, for r=1,2, are

    C₁¹=[0 -1 1; 1 -1 0; 0 0 1],
    C₁²=[1 -1 1; 0 0 -1; 0 1 -1],
    C₂¹=[0 1 0; -1 0 1; 0 0 1],
    C₂²=[1 0 1; 0 0 1; 0 -1 0].

Cᵢ⁰=Cᵢ³=(1). In degrees one and two their norms Nᵢʳ=Σ_{j=0}^{mᵢ−1}(Cᵢʳ)ʲ are

    N₁¹=[0 0 2; 0 0 1; 0 0 3],
    N₁²=[3 -1 2; 0 0 0; 0 0 0],
    N₂¹=[0 0 2; 0 0 2; 0 0 4],
    N₂²=[4 -2 2; 0 0 0; 0 0 0].

Nᵢ⁰=Nᵢ³=(mᵢ). These identities follow by multiplying the displayed matrices, and do not assert that the affine action on cochains can be replaced by its action on cohomology.

**P007 — Kernels and cokernels [CHARGED, with proof].** The kernels of Cᵢʳ−I in degrees 0,1,2,3 are respectively ℤ, ℤηᵢ, ℤaᵢ, ℤθᵢ. For r=1, the images are the entire first two coordinate planes: for i=1 the first and third columns of C₁¹−I generate that plane; for i=2 its second and third columns do. Hence the cokernel is ℤ, measured by the z-coordinate, with representative z. For r=2 the first column is zero. The other two columns are

    i=1: (−1,−1,1), (1,−1,−2);
    i=2: (0,−1,−1), (1,1,−1).

Their images are precisely the kernels of the primitive functionals

    λ₁(x,y,z)=3x−y+2z,
    λ₂(x,y,z)=2x−y+z.

Indeed in the first case λ₁=0 means y=3x+2z, and the vector is p(−1,−1,1)+r(1,−1,−2) with p=−z−2x, r=−z−x. In the second case y=2x+z, and the vector is p(0,−1,−1)+r(1,1,−1) with r=x, p=−x−z. Thus these cokernels are ℤ, represented by −αz, since λᵢ(0,−1,0)=1. Solving the displayed equations (C−I)x=0 gives the asserted kernels. This proves saturation, not merely a rational rank computation.

**P008 — Full invariant lattices and pairings [CHARGED].** The splitting V=ℤγ⊕K* is integral and equivariant. Apply P007 in adjacent degrees to obtain the following integral bases of (∧ʳV)^{Aᵢᵗ}:

    r=0: (1); r=1: (γ,ηᵢ); r=2: (γηᵢ,q);
    r=3: (h,ζᵢ); r=4: (vol).

P005 changes the intermediate bases (γηᵢ,aᵢ), (γaᵢ,θᵢ) by unimodular matrices. Put d₁=3,d₂=2. Expansion in the exterior algebra gives

    (γηᵢ)²=0, (γηᵢ)q=dᵢ vol, q²=12 vol;
    γh=0, γζᵢ=−vol, ηᵢh=−dᵢ vol, ηᵢζᵢ=0.

Thus the degree-two Gram matrix is [0 dᵢ; dᵢ 12], and the degree-one/degree-three pairing matrix is [0 −1; −dᵢ 0], of determinant −dᵢ. Each equality can also be checked by sorting the four factors into the order γ,u,w,δ and counting transpositions.

## The manifold argument

**P009 — Precisely stated standard inputs [FREE].** We use integral universal coefficients, integral Poincaré duality for closed oriented manifolds, and the resulting perfect cup pairing on cohomology modulo torsion. References are Hatcher, *Algebraic Topology*, Theorems 3.2 and 3.30 and Proposition 3.38. Cellular cohomology is Theorem 3.5; cellular homology is Theorem 2.35. The covering transfer is treated in §3.G; its needed construction is proved in P013. Hatcher, Example 2.48, supplies the homology exact sequence for a double mapping cylinder, including mapping tori. Our chosen gluing convention, integral cochain complex and unrolling pullback are established directly in P024–P024b; P025 proves the corresponding cohomology kernel–cokernel sequence. Finite generation may be taken from the standard finite-CW-type theorem for compact smooth manifolds, or from the explicit cells below; it does not require a cohomology computation. These references use the author's current [complete text](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). They are references to those statements, not to a finite-quotient computation or to a Cartan–Leray theorem in that book.

**P009a — Exact manifold maps used by the first proof [FREE; Stage-5 addition accepted after delta review].** Fix singular chains C_*(X;ℤ), cochains Hom(C_*(X),ℤ), the Alexander–Whitney cup product and the cap-product convention satisfying ⟨a cup b,z⟩=⟨b,a cap z⟩. On a simplex the cap operation evaluates a on its first r-dimensional face (r+1 vertices) and retains its last n−r face, with the usual integral boundary identity; this defines Hʳ(X)×H_n(X)→H_{n−r}(X). For any space X the UCT evaluation e_r sends a cocycle class to the homomorphism [z]↦a(z). Hatcher Theorem 3.2 states the exact sequence 0→Ext¹(H_{r−1}(X),ℤ)→Hʳ(X)→Hom(H_r(X),ℤ)→0, natural in X. In degree zero H_{−1}=0. No natural splitting is asserted.

Let M be a connected closed oriented n-manifold, with the chosen local integral orientation generators o_x∈H_n(M,M−{x}). Its fundamental class [M] is the unique element restricting to o_x for every x. Hatcher Theorem 3.26 supplies this class; Theorem 3.30 gives the isomorphism D_Mʳ(a)=a cap[M]:Hʳ(M)→H_{n−r}(M); groups in negative degree are zero. If M has finite CW type then each H_j(M) is finitely generated, because its finite cellular chain groups are finite free. Hatcher Proposition 3.38 says that a↦(b↦⟨a cup b,[M]⟩) is an isomorphism Hʳ(M)/tors→Hom(H^{n−r}(M)/tors,ℤ). These are the exact duality and perfect-pairing statements invoked here; the references are to [Hatcher, Algebraic Topology, Chapter 3](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf). Their proofs are the named standard theorems, with precisely the displayed maps and hypotheses.

For an orientation-preserving m-sheeted cover p:M→N of connected closed oriented n-manifolds, p_*[M]=m[N]. Indeed its local restriction at y is the sum of the m local generators at the preimages, each sent to o_y; uniqueness of the fundamental class identifies the global class. Naturality of cup product and evaluation then gives ⟨p*a cup p*b,[M]⟩=m⟨a cup b,[N]⟩. Thus the scale factor in P016–P017 belongs to the actual covering pullback.

**P010 — Fundamental group and its abelianization [FREE lemma / CHARGED application].** Under the general hypotheses of P004, the affine extension has presentation by commuting translations λ∈Λ and a generator G with GλG⁻¹=Aλ and Gᵐ=v. Its abelianization is (Λ/(A−I)Λ ⊕ ℤG)/(mG−[v]). The following normal-form proof applies for any such Λ,A,v,γ,m; only the subsequent rank-two calculation is particular. The deck transformations of ℝ⁴→Sᵢ are generated by integer translations and the affine lift Gᵢ(x)=Aᵢx+vᵢ/mᵢ. They satisfy GᵢλGᵢ⁻¹=Aᵢλ and Gᵢ^{mᵢ}=vᵢ. Conversely these relations put every word into λGᵢᵏ with 0≤k<mᵢ. If such a word is the identity, its γ-translation is γ(λ)+kσᵢ/mᵢ; this forces k=0 and then λ=0. Thus the presentation in the paper presents the actual deck group and hence the fundamental group, up to the harmless choice of opposite-group convention for concatenation.

Its abelianization is (Λ/(Aᵢ−I)Λ ⊕ ℤGᵢ)/(mᵢGᵢ−[vᵢ]). The map [λ]↦(γ(λ),ηᵢ(λ)) is an isomorphism Λ/(Aᵢ−I)Λ→ℤ². To verify the kernel explicitly, split Λ=ℤ(σᵢvᵢ)⊕K. On K, (B₁−I) has nonzero columns (−1,−1,1),(1,−2,0). A vector (x,y,z) with 2x+y+3z=0 is z times the first plus (x+z) times the second. For B₂ the columns are (−1,1,0),(−1,−1,1); a vector with x+y+2z=0 is (−x−z) times the first plus z times the second. The characters ηᵢ:K→ℤ are surjective. In the resulting coordinates the last relation is mᵢGᵢ=(σᵢ,0); eliminate the first coordinate to get ℤ² freely. The degree-one Hurewicz theorem therefore gives H₁(Sᵢ)=ℤ².

**P010a — Canonical presentation, abelianization and Hurewicz maps [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** Let Π be the group presented by translation generators t_λ (λ∈Λ), one G, and relations t_λt_μ=t_{λ+μ}, Gt_λG⁻¹=t_{Aλ}, Gᵐ=t_v. The map d:Π→Homeo(Λℝ) sends t_λ to x↦x+λ and G to x↦Ax+v/m. P010 proves existence and uniqueness of the normal form t_λGᵏ, 0≤k<m, so d is injective and its image is exactly the deck group of Λℝ→S. Give based loops the product which traverses the left loop first; the endpoint of the lifted loop starting at 0 then identifies π₁(S,π(0)) with this deck group, since lifts of a subsequent loop are obtained by the first endpoint deck transformation. If the opposite concatenation convention is used, compose with group inversion into the opposite group before abelianizing.

The abelianization map b:Π_ab→Q=(Λ/(A−I)Λ⊕ℤ)/(ℤ([v],−m)) is b([t_λ])=[([λ],0)], b([G])=[(0,1)]. These formulas respect the relations; conversely the same generator assignments into Π_ab define its inverse. In the specific data, the isomorphism aᵢ:Qᵢ→ℤ² is aᵢ([([λ],k)])=(σᵢmᵢγ(λ)+k,ηᵢ(λ)). The relation ([vᵢ],−mᵢ) maps to zero. P010's kernel witnesses and elimination prove bijectivity. Thus t_λ maps to (σᵢmᵢγ(λ),ηᵢ(λ)) and G maps to (1,0). Compose the inverse degree-one Hurewicz isomorphism with aᵢb to obtain the marked H₁ coordinates. The map H₁(T)→H₁(Sᵢ) sends λ to this same pair, since the loop [sλ] lifts to the translation endpoint λ. For any path-connected space the natural H¹ character map sends c to ([loop]↦⟨c,Hur[loop]⟩); UCT and Hurewicz make it an isomorphism. Its naturality proves that actual πᵢ* is restriction along λ↦t_λ. This supplies the covering/Hurewicz square, including the sign σᵢ.

**P011 — Torsion-freeness, with the UCT step expanded [FREE lemma / CHARGED application].** The reusable assertion is this: if M is a connected closed oriented four-manifold of finite CW type and H₁(M;ℤ) is free, all Hʳ(M;ℤ) are free. The integral UCT is

    0 → Ext¹(H_{r−1}(M),ℤ) → Hʳ(M;ℤ) → Hom(H_r(M),ℤ) → 0.

Here H⁰=ℤ and H¹=Hom(H₁,ℤ). Since H₁ is free, H²≅Hom(H₂,ℤ), which is free: H₂ is finitely generated, and the dual of a finitely generated abelian group is free. Duality gives H₂≅H², so H₂ is free as well. It gives H³≅H₁ and H⁴≅H₀=ℤ; cohomology above dimension four vanishes. This proves the general assertion without inferring integral freeness from rational Betti numbers. Apply it to Sᵢ using P003, P009 and P010. Thus H⁰(Sᵢ)=ℤ, H¹(Sᵢ)=ℤ², H²(Sᵢ) is free, H³(Sᵢ)=ℤ² and H⁴(Sᵢ)=ℤ, with no higher cohomology.

**P012 — Ranks and Euler characteristic [FREE lemma / CHARGED application].** For a covering p:X→Y of constant finite degree m with Y a finite CW complex, lift each open cell and its characteristic map from its contractible disc. There are m lifts of each open cell, so the lifted finite CW structure has m times as many cells in every dimension. Taking the alternating sum gives χ(X)=mχ(Y). Applying this to πᵢ gives χ(T)=mᵢχ(Sᵢ). The product circle decomposition gives χ(T)=(1−1)⁴=0. Thus χ(Sᵢ)=0. Duality gives b₃=b₁=2 and b₀=b₄=1, so 0=1−2+b₂−2+1 and b₂=2. We have proved

    Hʳ(Sᵢ) ≅ ℤ, ℤ², ℤ², ℤ², ℤ  (r=0,1,2,3,4),

and zero for r>4. Independently, rational transfer identifies quotient cohomology with the rational invariants, which have these ranks by P008.

**P012a — Cellular Euler characteristic and homology rank [FREE; Stage-5 addition accepted after delta review].** For a finite CW complex X with c_j oriented j-cells define χ_cell(X)=Σ_j(−1)^jc_j. Let z_j and b_j be the ranks of the cellular cycles and boundaries. The exact sequences 0→Z_j→C_j→B_{j−1}→0 and 0→B_j→Z_j→H_j→0, tensored with ℚ, give c_j=z_j+b_{j−1} and z_j=b_j+rank H_j. Alternating and summing cancels every b_j and proves χ_cell(X)=Σ_j(−1)^j rank H_j(X;ℤ), using the natural cellular/singular homology comparison of P021. Lifting characteristic discs of a finite m-cover gives a bijection between the cells over each fixed cell and the m-point fibre over its interior basepoint. Thus χ_cell(X)=mχ_cell(Y). This proof explicitly separates cell counting from its homological interpretation. If the base only has finite CW type, pull the cover back along a finite CW model K→Y. The lifted model map on total spaces is a homotopy equivalence: lift a homotopy inverse and its homotopies through the covering, or use the covering homotopy property on the pullback. The lifted finite CW cover has degree m. Homotopy invariance of homology therefore gives the same Euler identity for finite CW type.

**P013 — Transfer and injectivity [FREE lemma / CHARGED application].** For a finite covering p:X→Y of constant positive degree m, define a chain map τ:C_*(Y)→C_*(X) by summing all lifts of each singular simplex. A simplex has exactly m lifts because its domain is simply connected; restriction of lifts to faces is bijective onto the lifts of those faces, so τ commutes with boundary. The dual map tr:H*(X)→H*(Y) obeys tr p*=m. For the second identity suppose p is a principal G-cover: G acts by deck transformations freely and transitively on every fibre, and |G|=m. For a singular simplex σ in X, its G-translates are exactly the m distinct lifts of pσ. Hence p*tr=Σ_{g∈G}g*. A connected regular covering has this property, as does the quotient by the given free cyclic action here. Compactness is not needed for either transfer identity. Consequently ker p* is killed by m. Applied to the free groups in P011, this makes πᵢ* injective. Its image lies in the invariant subgroup because πᵢgᵢ=πᵢ. Over ℚ, the second identity makes every invariant class a pullback, proving the rational invariant assertion in P012.

**P014 — The degree-one image [FREE lemma / CHARGED application].** For any affine extension with the presentation of P010, an A-invariant character ξ:Λ→ℤ extends to the whole group if and only if m divides ξ(v): the value n on G must satisfy mn=ξ(v), and this condition respects every defining relation. Applying this general criterion, a homomorphism π₁(Sᵢ)→ℤ restricts to an invariant ξ∈V. Conversely ξ extends precisely when there is n∈ℤ with mᵢn=ξ(vᵢ): define its value on Gᵢ to be n and use the presentation in P010. Since ηᵢ(vᵢ)=0 and γ(vᵢ)=σᵢ,

    im πᵢ*|H¹ = ⟨mᵢγ,ηᵢ⟩.

The index is mᵢ and the intersection with ℤγ is mᵢℤγ. This determines an actual restriction map, not just an isomorphic rank-two group.

**P015 — Evenness of the quotient intersection form [FREE lemma / CHARGED application].** A finite-order real matrix is semisimple over ℂ: its minimal polynomial divides xᵐ−1, whose roots are simple in characteristic zero. Here Aᵢ has a real fixed plane and a real rotating plane. On the first choose any linear complex structure; on the second choose the complex structure for which the rotation is complex multiplication. Their sum commutes with Aᵢ. A constant complex structure descends through all translations to T, and gᵢ is holomorphic, so Sᵢ is a complex surface. Its canonical line is the line associated to the finite character detℂ(Aᵢ)⁻¹; the mᵢ-th tensor power is trivial. Therefore mᵢc₁(K_{Sᵢ})=0. P011 implies c₁(K_{Sᵢ})=0, hence c₁(TSᵢ)=0.

The coefficient reduction of c₁(E) is w₂(Eℝ), the degree-two instance of Milnor–Stasheff, *Characteristic Classes*, Problem 14-B. By Theorem 11.14, w=Sq(v). Since M is oriented, w₁=v₁=0. Its degree-two component gives w₂=v₂: positive Steenrod squares of 1 vanish. For x̄∈H²(M;ℤ/2), the defining property of the Wu class and the top-square identity give

    ⟨w₂x̄,[M]₂⟩ = ⟨v₂x̄,[M]₂⟩ = ⟨Sq²x̄,[M]₂⟩ = ⟨x̄²,[M]₂⟩.

Here M=Sᵢ is a closed oriented smooth four-manifold, and P011 makes H² torsion-free, so the preceding torsion Chern class is zero. Thus w₂(TSᵢ)=0 and every integral self-intersection is even. The cited locations are [Milnor–Stasheff, Theorem 11.14 and Problem 14-B](https://aareyanmanzoor.github.io/assets/books/characteristic-classes.pdf). No classification of complex surfaces is used.

**P015a — Complex structures, characteristic classes and their normalization [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** Throughout this general characteristic-class statement the bundle base X is paracompact Hausdorff; more generally one may assume the bundles are numerable. The bundle classification theorem gives classifying maps unique up to homotopy. Define c₁(E) by pulling back the universal integral first Chern class for a finite-rank complex bundle E, and define w_j(Eℝ) analogously using the universal Stiefel–Whitney class. Homotopy invariance makes these pullbacks independent of the classifying map. For the universal line class u∈H²(BU(1);ℤ), BU(1)=ℂP^∞, let μ:BU(1)×BU(1)→BU(1) classify tensor product. H² of the product is the direct sum of the two factor groups. Restricting μ*u to either factor gives u, because tensoring with the trivial line preserves a line bundle. Therefore μ*u=pr₁*u+pr₂*u. Pullback and iteration give c₁(L⊗M)=c₁(L)+c₁(M) and c₁(L^{⊗m})=mc₁(L). A trivial line has zero class since its classifying map factors through a point. As L⊗L* is trivial, c₁(L*)=−c₁(L). The universal splitting principle and Whitney sum formula give c₁(E)=c₁(det E): after the injective splitting pullback both sides are the sum of the first Chern classes of the line summands. These are the classification and characteristic-class conventions of Milnor–Stasheff, §§5.3 and 14; all quotient-manifold bases used here satisfy the stated hypotheses. The mod-two comparison is the identity cited in P015. On a closed n-manifold define v_r by ⟨v_r x,[M]₂⟩=⟨Sqʳx,[M]₂⟩ for x∈H^{n−r}(M;ℤ/2); mod-two duality makes this class unique. The Wu formula and Sq^{deg x}x=x² have the meanings used in P015. All evaluations use the displayed fundamental class.

Here the averaging projection Eᵢ=mᵢ⁻¹ΣAᵢʲ on ℝ⁴ has two-dimensional image Fᵢ and kernel Rᵢ. P002's matrices show (A₁²+A₁+I)|R₁=0 and (A₂²+I)|R₂=0. Choose an ordered real basis (f₁,f₂) of Fᵢ and set Jf₁=f₂,Jf₂=−f₁. On R₁ put J=(2A₁+I)/√3 and on R₂ put J=A₂. The two displayed polynomial identities give J²=−I and AJ=JA on each summand. The constant J descends through the affine quotient because each transition derivative is a power of Aᵢ. The canonical line has transition character χᵢ([k])=det_ℂ(Aᵢᵏ)⁻¹, using the linear derivative on (ℝ⁴,Jᵢ). Since χᵢ^{mᵢ}=1, its mᵢ-th tensor power has the explicit invariant constant nonzero frame induced by any nonzero complex top form raised to that power. Hence mc₁(K)=0; P011 makes it zero, and c₁(TS)=−c₁(K). P015 then proves evenness. The chosen complex orientation is not required to agree with a preselected orientation for the parity conclusion: changing the orientation negates an even integer.

The associated-line comparison just used is the specific bundle map kᵢ:T×_{C_i,χᵢ}ℂ→K_{Sᵢ}. Fix a nonzero constant complex two-form Ω on (ℝ⁴,Jᵢ); the quotient convention is (x,z)∼(ρᵢ(c)x,χᵢ(c)z). Define kᵢ([x,z]) to be the unique covector λ in the canonical line over πᵢ(x) satisfying (Dπᵢ,x)*λ=zΩ_x. Local invertibility of πᵢ gives existence, uniqueness, continuity and a local inverse. If x is replaced by ρᵢ([k])x, its derivative changes the pullback of Ω by detℂ(Aᵢᵏ); changing z by χᵢ([k]) compensates exactly. Hence the map is well defined and is a complex-line bundle isomorphism. Its mᵢ-th tensor power sends the class of Ω^{⊗mᵢ} to the stated nowhere-zero section, because χᵢ^{mᵢ}=1. This specifies the comparison and its tensor trivialization on their marked frames.

**P016 — Degree two: determinant and the common line [FREE lemma / CHARGED application].** Give Sᵢ the orientation from P003. If x,y∈H²(Sᵢ), then ⟨πᵢ*x·πᵢ*y,[T]⟩=mᵢ⟨xy,[Sᵢ]⟩, because an oriented covering sends [T] to mᵢ[Sᵢ]. If P is the two-by-two matrix of the image basis in the invariant basis of P008, its Gram matrix is PᵗQᵢP. The quotient pairing is unimodular by P009 and P011. Taking absolute determinants yields

    [Kᵢ²:im πᵢ*]² dᵢ²=mᵢ².

The indices are therefore 1 and 2. For i=1 the image is the whole invariant lattice. For i=2, if q descended, its square on S₂ would be 12/4=3, contradicting P015. An index-two subgroup has quotient ℤ/2; consequently its intersection with ℤq is exactly 2ℤq. This argument does not, by itself, identify a second basis vector of the full image.

**P017 — Degrees four and three [FREE lemma / CHARGED application].** In degree four the image is mᵢℤvol. Let I₁,I₃ denote the full indices in degrees one and three. The determinant of the pairing restricted to their image lattices has absolute value I₁I₃dᵢ by P008. It also has absolute value mᵢ²: both factors have rank two and the quotient pairing H¹⊗H³→ℤ is perfect. Thus mᵢI₃dᵢ=mᵢ², giving I₃=1 for i=1 and I₃=2 for i=2. For the second quotient η₂ descends, but ⟨η₂h,[T]⟩=−2 is not divisible by four. Hence h does not descend; the index-two quotient then gives im π₂*∩ℤh=2ℤh. For the first quotient the full degree-three invariant lattice descends.

**P017a — The reusable determinant and obstruction statements [FREE].** If an injective map between rank-r lattices has finite-index image I and inclusion matrix P, then |det P|=I. For a bilinear form Q on the target, the restricted Gram matrix is PᵗQP, whose determinant is (det P)²det Q. Thus if that restriction is m times a unimodular rank-r form, I²|det Q|=mʳ. For two possibly different lattices with a perfect rank-r source pairing, inclusion matrices P and R give restricted pairing PᵗQR; if it is m times the source pairing, their indices satisfy I_P I_R |det Q|=mʳ. These follow from determinant multiplicativity and an integral basis for each sublattice; |det P| equals the lattice index by the elementary volume formula, or integer row and column reduction. Covering-degree naturality supplies the factor m in P016–P017. A class whose pairing with one already descended class is not divisible by m cannot descend. If the quotient lattice has order two and a primitive line generator does not descend, the line intersection is twice that line: the map of the line to the quotient is then surjective with kernel 2ℤ. An odd value of the divided self-intersection similarly obstructs descent when the source form is even. These are general lattice and pairing facts; the values mᵢ,dᵢ and the classes q,h used above are their particular substitutions.

**P018 — What the manifold proof establishes and what needs correction [CHARGED].** P011–P017 prove all torsion-freeness and injectivity assertions, both index vectors, and all four line intersections. The paper's phrase “thus 2q is the primitive second generator” should be restricted to the line intersection: it does not follow that (γη₂,2q) is a basis of the full degree-two image. P041 below proves that the actual image is ⟨2γη₂,q−3γη₂⟩, and γη₂ does not descend. The line table and the numerical index table remain correct. The UCT and parity sentences are valid once expanded as above. The cellular remark requires the additional corrections explained in P019–P024.

## The finite cellular argument

**P019 — Why the affine cochains matter [FREE observation; CHARGED warning].** A one-vertex product cube decomposition of T cannot support the affine action as a cellular permutation: its unique vertex is moved by gᵢ. Replacing its cochains by the exterior algebra with zero differential and the action ∧Aᵢᵗ loses the translation. For example, even a nontrivial free rotation of a circle acts trivially on its cohomology; group cohomology of C_m with these zero-differential coefficients has ℤ/m in arbitrarily high degrees, while the quotient circle does not. Also, a periodic resolution is infinite. There is no unqualified “finite total complex” obtained by tensoring it with a bounded complex. To compute through degree four by truncation one must at least retain the outgoing differential from degree four to degree five. We instead reduce to the finite invariant cochain complex of a genuinely free cellular action.

**P020 — Free cellular quotient comparison: exact statement [FREE theorem].** Let G be a finite group and X a finite CW complex with a cellular action such that every open cell has trivial setwise stabilizer, and choose orientations equivariantly from one representative in each orbit. Let Y=X/G with its quotient CW structure and p:X→Y. On cochains use the left action g·c=(g⁻¹)*c. For a cyclic group one may choose the inverse generator, so the matrices below may use B*; invariants and norms are unchanged. With Cʳ=Homℤ(C_r^{cell}(X),ℤ), the quotient map induces an isomorphism of cochain complexes

    C*_{cell}(Y;ℤ) → (C*)^G.

Under cellular-to-singular cohomology comparison, the inclusion (C*)^G→C* induces exactly p*:H*(Y;ℤ)→H*(X;ℤ). In particular Hʳ(Y;ℤ)≅Hʳ((C*)^G), naturally with this pullback. If P_*→ℤ is a projective ℤG-resolution of the trivial module, the augmentation map

    (C*)^G → Tot Hom_{ℤG}(P_*,C*)

is a quasi-isomorphism. Therefore

    Hʳ(Y;ℤ) ≅ 𝔥ʳ(G;C*) := Hʳ(Tot Hom_{ℤG}(P_*,C*)).

Here 𝔥 denotes hypercohomology of a complex, not ordinary group cohomology of one coefficient module. All comparisons must include the map induced by p; an abstract isomorphism of the groups alone is insufficient.

**P020a — Cellular maps and the comparison square [FREE; Stage-5 addition accepted after delta review].** For a finite oriented CW realization X, set C_n^c(X)=H_n(Xⁿ,Xⁿ⁻¹;ℤ), with basis the oriented relative disc classes. The relative connecting map followed by passage to H_{n−1}(Xⁿ⁻¹,Xⁿ⁻²) is ∂_n. Its (e,f) coefficient is the incidence degree of the attaching map along f. Pair exactness gives ∂²=0. Set C_cⁿ(X)=Hom(C_n^c(X),ℤ), with d=Hom(∂,ℤ). A cellular map a:X→Y gives a_#^c on the relative groups and a_c*=Hom(a_#^c,ℤ); naturality of connecting maps makes these chain and cochain maps. The natural cellular comparison β_X:Hⁿ(C_c*)→Hⁿ_sing(X) satisfies β_X Hⁿ(a_c*)=a*β_Y. This is the naturality in the skeletal proof of Hatcher Theorems 2.35 and 3.5: every relative map and connecting map used to construct the comparison commutes with a. Cup products mentioned below are compared with singular cup products through β, or through an explicit ordered triangulation; no arbitrary product on the incidence complex is assumed.

For a free cell action the quotient p sends each oriented cell generator to its orbit generator. If e is a representative top cell and [f] a face orbit, its quotient incidence is Σ_{f′∈[f]}[∂e:f′]. Consequently I:C_c*(X/G)→C_c*(X)^G is I(c)(e)=c([e]), with inverse evaluation on an orbit representative; invariance makes the inverse independent of that choice. The cochain equality inc∘I=p_c* and the preceding β square give the precise pullback assertion of P020.

**P021 — Proof of the comparison [FREE].** Each quotient cell is the image of one cell orbit and is mapped homeomorphically on its interior. Lifting characteristic maps and their oriented faces identifies the incidence number downstairs with the sum of the incidences to all lifts of a face. A cochain downstairs is thus exactly a cochain upstairs constant on oriented cell orbits, and this identification commutes with coboundary. Cellular-to-singular comparison applied to p gives the asserted pullback square. For completeness, the cellular comparison uses the skeletal filtration: H_j(Xⁿ,Xⁿ⁻¹) is zero unless j=n and is one copy of ℤ per oriented n-cell when j=n. Excision reduces this to (Dⁿ,Sⁿ⁻¹); the relative long exact sequences identify the connecting maps with the incidence boundary. The same argument on cochains, or its dual together with free relative chain groups, gives the natural comparison. This is exactly the cellular comparison input in P009, not a statement that taking invariants is exact on arbitrary G-modules.

**P021a — Coinduced modules for any projective resolution [FREE].** Each Cʳ is a finite direct sum of Map(G,ℤ), with (g·f)(h)=f(g⁻¹h), because the oriented cell orbits are free. For any ℤG-projective resolution P_*→ℤ, evaluation at 1∈G gives an isomorphism of cochain complexes

    Hom_{ℤG}(P_*,Map(G,ℤ)) ≅ Hom_ℤ(P_*,ℤ).

Its inverse sends φ to p↦(h↦φ(h⁻¹p)). To check equivariance, its value on gp at h is φ(h⁻¹gp), which is the value of g acting on the function for p at h; evaluation and this formula are inverse by equivariance. Both commute with precomposition by the resolution differential. After forgetting G the augmented resolution is split exact. Indeed a ℤG-projective module is a direct summand of a free ℤG-module and hence ℤ-projective. The augmentation onto the projective module ℤ splits; its kernel is projective as a direct summand of P₀. Inductively each surjection from P_j onto the previous kernel splits and its kernel is projective. Applying Hom_ℤ(−,ℤ) to these split sequences leaves an exact augmented cochain complex. Its cohomology is ℤ in degree zero and zero in positive degrees. Finite direct sums give row exactness for each Cʳ, with degree-zero cohomology (Cʳ)^G, identified by augmentation. No exactness of invariants on arbitrary G-modules has been assumed.

**P021b — Explicit total-complex comparison [FREE].** Give Hom_{ℤG}(P_p,Cʳ) bidegree (p,r), with horizontal differential d_h induced by P and vertical differential d_v induced by C. The total differential is d_h+(−1)^p d_v; its square is zero since d_h and d_v commute. For a total n-cocycle choose the largest nonzero resolution degree p>0. Its equation in bidegree (p+1,n−p) says that the component at (p,n−p) is horizontally closed. P021a writes it as a horizontal boundary of a component in (p−1,n−p). Subtract the total boundary of that primitive; the chosen component disappears and the only possibly new component has resolution degree p−1. Iteration leaves only a resolution-zero component, which is horizontally closed and a cellular cocycle. Horizontal closedness means that it factors through the augmentation as an invariant cellular cochain. This proves surjectivity from the invariant complex to total cohomology. For injectivity suppose an invariant cellular cocycle is the total boundary of u. Remove the positive-resolution components of u in the same way: its boundary has no positive-resolution components, so its highest component is horizontally closed. Subtract total boundaries from u; this leaves its boundary unchanged and lowers the largest resolution degree. The remaining resolution-zero primitive is invariant since its boundary has no resolution-one component. It is therefore a primitive in the invariant complex. In total degree zero there are no primitives of negative total degree, so injectivity is immediate. Every elimination terminates because a fixed total degree has finitely many first-quadrant bidegrees. This proves the quasi-isomorphism for the arbitrary resolution in P020.

**P021c — Inversion between the two coinduced conventions [FREE; Stage-5 addition accepted after delta review].** Let L=Map(G,ℤ) with (g·_L f)(h)=f(g⁻¹h), and let R be the same abelian group with (g·_R f)(h)=f(hg). The latter is coinduction from the trivial subgroup in the right-translation convention. Define I:L→R by I(f)(h)=f(h⁻¹). It is ℤ-linear, I²=id, and I(g·_L f)(h)=f(g⁻¹h⁻¹)=(g·_R I(f))(h), so it is an equivariant isomorphism. Evaluation at 1 is unchanged. In the R convention the inverse of evaluation sends φ to p↦(h↦φ(hp)); composing with I gives exactly P021a's inverse with h⁻¹. Precomposition by every resolution differential commutes with I, so this is also the cochain-convention comparison for any projective resolution.

**P022 — The periodic matrices and norm [FREE].** For G=C_m=⟨s⟩, put R=ℤ[s]/(sᵐ−1), ν=1+s+⋯+s^{m−1}. The free resolution has P_j=R for every j≥0, augmentation ε(Σa_jsʲ)=Σa_j, odd differential multiplication by s−1, and even positive differential multiplication by ν. Products of consecutive differentials vanish. If (s−1)a=0, all coefficients of a are equal, so a is a multiple of ν. If νa=0, then Σa_j=0, and a=(s−1)b, obtained recursively by solving b_{j−1}−b_j=a_j around the cycle; the zero sum closes the recursion. The same recursion proves ker ε=im(s−1). Thus this is indeed a resolution.

For a cochain module with action G_r, Hom_R(P_p,Cʳ)=Cʳ; the horizontal differentials alternate G_r−I and N_r=I+G_r+⋯+G_r^{m−1}. With bidegree (p,r), the total differential is horizontal differential plus (−1)^p times cellular coboundary. These are explicit integer block matrices. The notation “resolution tensored with cochains” must be interpreted as this Hom double complex, or an explicitly equivalent dual-tensor construction, not as ordinary group cohomology applied separately to Hʳ(T).

**P022a — Coefficient recurrence and signed norm blocks [FREE; Stage-5 addition accepted after delta review].** Index coefficients of ℤ[C_m] by 0,…,m−1 and read indices modulo m. If Σa_j=0, choose b_{m−1}=0 and b_j=−Σ_{k=0}^j a_k for 0≤j<m−1. Then b_{j−1}−b_j=a_j, including j=0 and j=m−1, so (s−1)b=a. If (s−1)a=0 then all a_j are equal; νa=(Σa_j)ν. These formulas prove each exactness assertion of P022 with explicit witnesses.

For a specified generator s of exact order m, the bijection j↦sʲ from {0,…,m−1} to C_m identifies Σ_{g∈C_m}ρ(g) with Σ_{j=0}^{m−1}ρ(s)ʲ. If b_r:ℤ^{c_r}→Cʳ is the chosen cell basis, the norm matrix is b_r⁻¹(Σρ(g))b_r=ΣG_rʲ where G_r=b_r⁻¹ρ(s)b_r. In Totⁿ=⊕_{p+r=n}Cʳ the component of d z at (p,r), p+r=n+1, is h_{p−1,r}z_{p−1,r}+(−1)^p d^{r−1}z_{p,r−1}; an absent component is zero. Here h_{q,r}=G_r−I for q even and N_r for q odd. This gives the actual signed blocks, including p=0 and r=0, of the Hom totalization used in P021b.

**P023 — A free cellular model retaining the translation [FREE lemma / CHARGED application].** Suppose B:Y→Y is a cellular homeomorphism of a finite CW complex, Bᵐ=id, and it permutes the oriented cells with possible signs. Give the circle ℝ/ℤ the m vertices j/m and the m intervening edges. On X=(ℝ/ℤ)×Y let s(t,y)=(t−1/m,By). Every product cell has trivial setwise stabilizer, since its circle cell does. This is a free cellular action even if B has fixed points in Y. Its quotient is M_B. Thus P020 applies to the actual four-torus once Y and B have been given the cell structures below. The periodic matrices of P022 on X have m copies of each vertical cell and each prism cell; the action is the cyclic permutation of the copies combined with the displayed action of B. This specifies every entry of the unreduced resolution complex.

**P024 — The finite quotient complex and unrolling map [FREE lemma, with proof].** Write Eʳ=Cʳ_{cell}(Y;ℤ), dʳ:Eʳ→Eʳ⁺¹, Gʳ=B* and Nʳ=Σ(Gʳ)ʲ. Orient prism cells so that the finite quotient cochain complex is

    Qⁿ=Eⁿ ⊕ Eⁿ⁻¹,
    Dⁿ(a,b)=(dⁿa, (Gⁿ−I)a−dⁿ⁻¹b).                 (1)

Terms outside 0≤r≤dim Y are zero. Formula (1) follows by listing the two end faces and the side faces of each prism; the end faces give G−I and the product boundary gives the minus sign. It squares to zero because dG=Gd. The product circle cochains are

    Pⁿ=Eⁿ ⊕ Eⁿ⁻¹,   d_P(a,c)=(da,−dc).

The m-fold unrolling induces, after the standard product-circle identification, the cochain map

    Fⁿ(a,b)=(a,Nⁿ⁻¹b).                              (2)

**P024a — Circle subdivision equivalence with an explicit homotopy [FREE].** Write the subdivided circle chains as vertices v₀,…,v_{m−1} and positive edges e_j:v_j→v_{j+1}, with indices modulo m. Its boundary is ∂e_j=v_{j+1}−v_j. The one-vertex circle complex has one vertex v and one edge e, with zero boundary. Define chain maps

    J(v)=v₀,             J(e)=Σ_j e_j;
    K(v_j)=v,           K(e_j)=0 (j<m−1),  K(e_{m−1})=e.

The chain-map equations follow from the telescoping sum of edge boundaries and from K(v_{j+1}−v_j)=0. We have KJ=id. Set H(v_j)=Σ_{k<j}e_k and H(e_j)=0. On vertices ∂H(v_j)=v_j−v₀. On edges with j<m−1, H∂e_j=e_j; on the last edge it is −Σ_{k<m−1}e_k=e_{m−1}−Σ_k e_k. Hence

    ∂H+H∂=id−JK.

These formulas also cover m=1. Tensoring with the cellular chains of Y preserves the homotopy: for the usual tensor differential, H⊗id has degree one and the two cross terms cancel by the degree sign. Thus J is a chain homotopy equivalence also for the cellular product with Y. Dualizing J evaluates a cochain's vertex component at v₀ and sums its prism components. This is a map from subdivided cochains to the one-vertex product cochains, with the direction and differential now fixed.

**P024b — Identification of the actual unrolling pullback [FREE].** Lift a quotient cochain (a,b) along (t,y)↦[mt,y]. Its successive vertex and prism components are Gʲa and Gʲb: at t=j/m the image is [j,y]=[0,Bʲy], and on the following prism the same gluing identifies the y-coordinate with Bʲy. Composing actual cellular covering pullback with the dual of J from P024a therefore gives

    (a,b) ↦ (a,Σ_{j=0}^{m−1}Gʲb) = (a,Nb).

This proves (2) as an actual induced map, including when the cellular differential d of Y is nonzero. Independently, d_PF=FD follows from dN=Nd and N(G−I)=Gᵐ−I=0. The cellular-to-singular naturality of P020 identifies this map with singular covering pullback, preserving its integral extension information.

**P024c — Named prism comparison maps [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** Let q:X_m=(ℝ/ℤ)×Y→X_m/C_m have the subdivided product cells of P023. The homeomorphism h:X_m/C_m→M_B is h(q(t,y))=[mt,y], so u_m=hq. The quotient prism basis identifies C_c*(M_B) with Q. Let L=u_{m,c}*:Q→C_c*(X_m) be its actual cellular pullback in that basis. Write J_Y=J⊗id as in P024a and P=Hom(C_*(S¹_one)⊗C_*(Y),ℤ). Then F=J_Y*L is a cochain map and its degree-n components are precisely (a,b)↦(a,N^{n−1}b). Let β_Q and β_P denote cellular/singular comparison, using h for Q and the subdivision comparison for P. They obey β_P Hⁿ(F)=u_m*β_Q. This follows by applying the naturality square P020a to u_m and the chain homotopy equivalence J_Y, whose generator maps are the oriented subdivision of the underlying circle. Its geometric comparison is the identity of that circle, not a map collapsing cochains in the opposite direction.

For the two specified affine quotients, distinguish β_Qⁿ:Hⁿ(Qᵢ)→Hⁿ(M_{Bᵢ}) from the transported comparison βᵢⁿ:=(Φᵢ)*β_Qⁿ:Hⁿ(Qᵢ)→Hⁿ(Sᵢ). Then

    πᵢ* βᵢⁿ = Ψᵢ* β_Pⁿ Hⁿ(Fᵢ).

Indeed the left side is (Φᵢπᵢ)*β_Qⁿ=(u_{mᵢ}Ψᵢ)*β_Qⁿ by P004a; the preceding comparison square gives the right side. Thus every cocycle in P027 or P036 represents its actual Sᵢ-class via βᵢ, and its marked torus pullback uses Ψᵢ* explicitly. This fixes the domains of all maps without identifying distinct spaces definitionally.

**P025 — An elementary exact sequence for (1) [FREE lemma / CHARGED application].** Projection to a gives

    0 → coker(G^{n−1}−I on Hⁿ⁻¹(E))
      → Hⁿ(Q) → ker(Gⁿ−I on Hⁿ(E)) → 0.           (3)

Indeed a cocycle (a,b) has da=0 and (G−I)a=db. Thus [a] is invariant. Every invariant [a] admits such b by the definition of equality in Hⁿ(E). If [a]=0, subtract D(c,0), where dc=a, to obtain (0,b′) with db′=0. The remaining identifications of b′ are its coboundaries and (G−I) applied to cocycles. These observations prove exactness and surjectivity, including both end identifications. In our cases both end groups are ℤ in every intermediate degree by P007. They split as abelian groups by lifting a generator of the right group. The following tables give explicit lifts and representatives, so the splitting need not be chosen abstractly.

**P025a — Maps and a specified splitting of the exact sequence [FREE; Stage-5 addition accepted after delta review].** Here E* is any nonnegative cochain complex of abelian groups with differential d, and G:E*→E* is any cochain automorphism. Define Qⁿ=Eⁿ⊕Eⁿ⁻¹ and D(a,b)=(da,(G−I)a−db), taking negative degrees to be zero. The identities d²=0 and dG=Gd give D²(a,b)=(0,(G−I)da−d(G−I)a+d²b)=(0,0). This defines the algebraic cochain complex without a CW realization or a finite-order assumption. Its geometric application is the later identification with P023's actual prism differential.

Write V^{n−1}=coker(H^{n−1}(G)−1) and Wⁿ=ker(Hⁿ(G)−1). The injection κ_n:V^{n−1}→Hⁿ(Q) sends the coset of a closed b to [(0,b)]. The projection ρ_n:Hⁿ(Q)→Wⁿ sends [(a,b)] to [a]. A change of representative b by dc+(G−1)e, de=0, changes (0,b) by the explicit Q-boundary D(e,−c)=(0,(G−I)e+dc). Changing (a,b) by D(c,e) changes a by dc, since pr₁D(c,e)=dc. Thus both maps are well defined. P025 proves separately that κ_n is injective, im κ_n=ker ρ_n and ρ_n is surjective. If Wⁿ is free with specified basis w_j and specified Q-cocycle lifts (a_j,b_j), define s_n(Σt_jw_j)=Σt_j[(a_j,b_j)]. Then ρ_ns_n=id, and the isomorphism V^{n−1}⊕Wⁿ→Hⁿ(Q) is (v,w)↦κ_n(v)+s_n(w). Its inverse sends x to (κ_n⁻¹(x−s_nρ_nx),ρ_nx), where the first inverse is taken on im κ_n. This is a chosen splitting with values on every basis generator, not an assertion of a canonical splitting without chosen lifts.

**P026 — Order three: a genuinely equivariant cube [CHARGED].** In K use the basis

    k₁=(0,1,0), k₂=(−1,0,1), k₃=(1,−1,0).

Its matrix H=[0 −1 1; 1 0 −1; 0 1 0] has determinant 1. B₁ sends k₁↦k₃↦k₂↦k₁. The product cube decomposition of Y in this basis is preserved. With cochain bases the vertex, the three edges, the pairs (12,13,23), and the top cube, all dʳ are zero and

    G⁰=G³=(1),
    G¹=[0 0 1; 1 0 0; 0 1 0],
    G²=[0 −1 0; 0 0 −1; 1 0 0].

The norms are N⁰=N³=(3), N¹ the three-by-three all-ones matrix, and

    N²=[1 −1 1; −1 1 −1; 1 −1 1].

The original characters have coordinates α=(0,−1,1), β=(1,0,−1), z=(0,1,0). Thus η=(1,1,1), a=(1,−1,1), θ=1. This is a marked cellular model, not merely a complex with the correct ranks.

**P027 — Order-three cocycles [CHARGED].** In Qⁿ=Eⁿ⊕Eⁿ⁻¹ a basis of cohomology is represented by the following list. An omitted component is zero; e₂=(0,1,0), e₃=(0,0,1).

| n | cocycles | pullbacks in H*(T) |
|---|---|---|
|0|(1,0)|1|
|1|(η,0), (0,1)|η, 3t|
|2|(a,0), (0,e₂)|a, tη|
|3|(1,0), (0,e₃)|θ, ta|
|4|(0,1)|3tθ|

For n=2, e₂ represents z in the coinvariants. For n=3, e₃ represents −αz, since αz=(0,0,−1). P007 and P025 prove that these cocycles are integral bases, and P026 together with (2) gives every pullback in the last column. All differentials and norms used here have been displayed.

**P028 — Order four: the invariant polyhedron [CHARGED].** On Kℝ with coordinates (x,y,z), set X=x, Y=y, Z=x+y+2z. The lattice becomes

    L={(X,Y,Z)∈ℤ³ : X+Y+Z is even},

and B₂ becomes R(X,Y,Z)=(−Y,X,Z). Let

    P={|X±Y|≤1, |X±Z|≤1, |Y±Z|≤1}.

This is a rhombic dodecahedron. Its vertices are the six points ±e_j and the eight points (±1/2,±1/2,±1/2). It is a fundamental Voronoi polyhedron of L, as follows directly. The inequalities say that the origin is at least as close as every lattice vector with two entries ±1 and the third zero. They imply the same for every l∈L: at an axial vertex, |l_j|≤|l|²/2 (when |l_j|=1 the parity condition forces another odd entry); at a half-diagonal vertex, |Σ±l_j|≤Σ|l_j|≤Σl_j². Convexity gives the inequality throughout P. Conversely the nearest-point inequalities for those twelve short vectors give P. Every point has a nearest lattice vector, since only finitely many lattice vectors lie in any bounded ball. Therefore the translates of P cover ℝ³ and have disjoint interiors. Their boundary face identifications are translations in L. Rotation R preserves both P and L.

**P029 — Cell labels and orientations for P/L [CHARGED].** To keep all coordinates integral, the following labels are doubled coordinates. Normalize a finite set of vertices by translating its lexicographically least vertex v to

    ρ(v)=(v₁ mod 2, v₂ mod 2,
           (v₃ mod 2)+(Σv_j−Σ(v_j mod 2)) mod 4).

Remainders are nonnegative. The translation lies in 2L; this normalization is unchanged by any translation in 2L. Choose edge orientation from its smaller to its larger endpoint. Orient a rhombus by the cycle starting at its least vertex and proceeding first to its lesser adjacent vertex. These rules determine signs completely. There are three vertex classes, eight edge classes and six face classes:

    vertices: (0,0,2), (1,1,1), (1,1,3).
    edges:
    1: (0,0,2)—(1,−1,1)    2: (0,0,2)—(1,−1,3)
    3: (0,0,2)—(1,1,1)     4: (0,0,2)—(1,1,3)
    5: (1,1,1)—(2,0,0)     6: (1,1,1)—(2,2,2)
    7: (1,1,3)—(2,0,4)     8: (1,1,3)—(2,2,2).
    faces (vertex sets; the orientation is the preceding cycle rule):
    1: {(0,0,2),(1,−1,1),(1,−1,3),(2,−2,2)}
    2: {(0,0,2),(1,−1,1),(1,1,1),(2,0,0)}
    3: {(0,0,2),(1,−1,3),(1,1,3),(2,0,4)}
    4: {(0,0,2),(1,1,1),(1,1,3),(2,2,2)}
    5: {(1,1,1),(2,0,0),(2,2,2),(3,1,1)}
    6: {(1,1,3),(2,0,4),(2,2,2),(3,1,3)}.

There is one top cell, oriented by dx∧dy∧dz. Exhaustion can be checked without guessing identifications: P has the fourteen listed vertices, its twelve faces have normals (±1,±1,0) and their coordinate permutations, and two vertices on a face are adjacent exactly when their squared distance in doubled coordinates is 3. Normalize each resulting face and edge by ρ. The lists above are exactly the distinct results. Opposite faces pair by the corresponding short lattice vector, with opposite boundary orientations; thus the top cellular boundary is zero. Convex faces and their translation gluings give a finite CW structure on ℝ³/L. Its open cells are images of face interiors, so the enumeration also verifies that no additional identifications have been omitted.

**P029a — Literal attaching maps for the polyhedral quotient [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** The following radial-parametrization lemma is FREE. Let Q be a compact convex k-polytope with nonempty relative interior, let b be an interior point, and let L:ℝ^k→span(Q−b) be an oriented linear isometry. Write Q−b={y:λ_j(y)≤a_j for all j}, with a_j>0. For k>0 and ω∈S^{k−1} put

    r(ω)=1/max_j(λ_j(Lω)/a_j).

Boundedness of Q makes the denominator positive: if every λ_j(Lω) were nonpositive, the whole ray in direction Lω would belong to Q−b. It is a continuous finite maximum, so r is positive and continuous. Define h(0)=b and h(tω)=b+t r(ω)Lω for 0<t≤1. In each direction r is exactly the terminal radius of Q. Consequently h is bijective; for y≠b its inverse has direction ω=L⁻¹(y−b)/‖y−b‖ and radial coordinate ‖y−b‖/r(ω). The positive minimum and finite maximum of r on the compact sphere give continuity of h and its inverse at the centre. Thus h:D^k→Q is a homeomorphism, taking the boundary exactly to the relative boundary of Q. It preserves the orientation transported by L: interpolate its positive radial factor with a positive constant to obtain an isotopy through radial homeomorphisms, and the constant-factor map preserves that orientation. For k=0 use the unique map to the vertex.

For the CHARGED application, take Q to be each convex face in P028's tiling, b=b_Q its barycentre, and L=L_Q an oriented orthonormal coordinate map with P029's orientation. Denote the resulting specified radial homeomorphism by h_Q. The characteristic map is χ_Q:D^{dim Q}→Q→ℝ³/L, and its attaching map is the restriction to the boundary sphere. Normalize each face by P029's ρ and use the indicated lattice translation on every face occurrence. These are exactly P029's endpoint, edge and face identifications. Distinct open-face orbit representatives have disjoint images, every point lies in one such image, and the finite closed-face cover gives the weak topology. This proves the finite CW realization used in P030.

The order-three cube realization is constructed in the same order: P026's unimodular basis gives the cube tiling, and its permutation equation gives the equivariant action. Apply the FREE radial lemma to each oriented product cube and compose with the lattice quotient; the boundary restrictions are the opposite-face translation identifications. This constructs Y itself. Only after this construction is P023's subdivided-circle product formed with that Y. No circle-product theorem assuming a pre-existing CW realization of Y is used to construct Y.

**P030 — Order-four cellular differentials [CHARGED].** The cochain ranks are (3,8,6,1). Write c=(c₁,c₂,c₃)∈E⁰ and v=(v₁,…,v₈)∈E¹. Listing the oriented endpoints and the four sides of each oriented rhombus gives

    d⁰c=(−c₁+c₃,−c₁+c₂,−c₁+c₂,−c₁+c₃,
          c₁−c₂,c₁−c₂,c₁−c₃,c₁−c₃),
    d¹v=(v₁−v₂−v₅+v₇,
          v₁−v₃−v₅+v₈,
          v₂−v₄+v₆−v₇,
          v₃−v₄+v₆−v₈,
         −v₁+v₄+v₅−v₆,
         −v₂+v₃+v₇−v₈),
    d²=0.

For example, the oriented boundary of face 1 is edge 1−edge 5+edge 7−edge 2, yielding the first row. The other five rows follow by the same four-side rule with the labels in P029. Substitution gives d¹d⁰=0. This supplies all integer entries of E*, not just the induced maps on cohomology.

**P031 — Order-four cellular action and norms [CHARGED].** Normalize the R-images of the labels and compare orientations. On cochains the result is

    G⁰(c₁,c₂,c₃)=(c₁,c₃,c₂),
    G¹v=(v₃,v₄,−v₇,−v₅,v₈,−v₁,v₆,−v₂),
    G²w=(w₄,w₆,w₅,−w₁,w₂,w₃),
    G³=1.

Each is a signed permutation matrix, its fourth power is I, and dG=Gd, verified row by row with P030. For example R sends the first oriented edge to the third and the third to the negative of the seventh; these give the first and third rows of G¹. The norms are

    N⁰c=(4c₁,2c₂+2c₃,2c₂+2c₃),
    N¹v=(s,t,s,t,−t,−s,−s,−t),
      s=v₁+v₃−v₆−v₇, t=v₂+v₄−v₅−v₈,
    N²w=(0,h,h,0,h,h), h=w₂+w₃+w₅+w₆,
    N³=4.

Thus all resolution matrices, all invariant-complex matrices (1), and the pullback matrices (2) are now explicit over ℤ. In particular Q has ranks (3,11,14,7,1), is zero above four, and requires no infinite matrix reduction.

**P032 — Integral marking in degree one [CHARGED].** The coordinate characters α=x, β=y, z=z of Y are represented by the following closed edge cochains:

    X=(0,0,0,0,1,1,1,1),
    Y=(−1,−1,0,0,0,1,0,1),
    Z=(0,1,0,0,−1,−1,0,−1).

Here capital X,Y,Z denote cochains, not the Euclidean coordinates of P028. To verify the marking, for an edge from a to b in doubled coordinates, subtract the chosen representatives ρ(a),ρ(b) from its endpoints. Their difference l=(b−ρ(b))−(a−ρ(a)) belongs to 2L. Its values under the original lattice characters are l₁/2, l₂/2, (l₃−l₁−l₂)/4, exactly the three rows above. On a closed edge loop the endpoint corrections telescope, so these cochains evaluate to the coordinates of the lifted loop's lattice displacement. They are therefore the actual coordinate classes.

For an arbitrary closed v, subtract d⁰(0,v₂,v₁). The first two coordinates become zero; the six equations d¹v=0 then give the unique form

    (0,0,r,s,t,s+t,t,r+t).

In these three free coordinates the columns X,Y,Z are (0,0,1),(1,1,−1),(−1,0,0), a matrix of determinant 1. Thus they form an integral basis of H¹(E), not merely a rational basis. Also H⁰(E) is generated by ε=(1,1,1).

**P033 — Integral marking in degree two [CHARGED].** Since d²=0, all face cochains are closed. Define

    U=(0,1,1,0,0,0), V=(1,0,−1,0,0,0), W=(0,1,0,0,0,0),
    p(w)=(w₁+w₃+w₅,
          w₁+w₄+w₅−w₆,
         −w₁+w₂−w₃+w₄).

Then p(U),p(V),p(W) are the standard basis of ℤ³ and pd¹=0. Conversely, subtract p₁(w)U+p₂(w)V+p₃(w)W. The remaining vector has p=0 and equals d¹r, where r₁=−w₅, r₂=w₄−w₆, r₃=w₄ and r₄=⋯=r₈=0; the last three coordinates w₄,w₅,w₆ are unchanged by the subtraction. Direct substitution verifies all six entries. Consequently H²(E)=ℤ³ with this basis, and H³(E)=ℤ generated by the top cochain 1.

**P034 — Why U,V,W are αβ,αz,βz [CHARGED].** This marking is essential to an index calculation. Triangulate each rhombus along a diagonal in its lift. The rational cochains obtained by integrating dx∧dy, dx∧dz, dy∧dz over the oriented polygon, using the original coordinates x=X,y=Y,z=(Z−X−Y)/2, are

    A=(0,1/2,1/2,0,1/2,1/2),
    B=(1/4,−1/4,−1/4,1/4,0,−1/2),
    C=(−1/4,1/2,0,1/4,1/4,1/4).

These values follow from the polygon formula (1/2)Σ(x_j y_{j+1}−y_j x_{j+1}), with the relevant pair of coordinates. Their cohomology classes are the rational images of the coordinate cup products. One elementary justification is to use on each lifted triangle the displacement one-cochains: the antisymmetrized cup product has value one-half of the determinant of its two edge displacements, hence is the triangle area. Explicitly, if f,g are the two closed displacement one-cochains and h(e)=f(e)g(e)/2 on an edge, then on a triangle δh=−(f₀₁g₁₂+g₀₁f₁₂)/2. Thus the ordered cup product differs from the antisymmetrized one by −δh. On a coordinate parallelogram subdivided into its two triangles, the total antisymmetrized value is the determinant of its lattice edge vectors. Endpoint corrections in P032 are coboundaries and do not change the class. This proves the marking by evaluation on lattice parallelograms, without a de Rham isomorphism assumption.

For an explicit check, a basis of cellular two-cycles consists of the columns

    Z₂=[−1  1 −1;
         1  0  1;
        −1  1  0;
         1  0  0;
         0  1  0;
         0  0  1].

Solving (d¹)ᵗc=0 gives precisely these columns with arbitrary integer coefficients. The periods of A,B,C on them are (0,1,1), (0,0,−1), (1,0,1), respectively; these equal the periods of U,V,W. Their determinant is a unit. Therefore U,V,W have exactly the asserted integral markings, since P033 has already proved torsion-freeness. The top cell integrates dx∧dy∧dz to 1: the polyhedron has Euclidean volume 2 in (X,Y,Z), and the coordinate change has determinant 2. Thus the top cochain represents θ=αβz with the stipulated orientation.

**P035 — Induced matrices and torsion-freeness [CHARGED].** P032–P034 and P031 give the matrices C₂¹,C₂²,C₂³ of P006 on H*(E). This can be verified without a general naturality theorem: apply G¹ to X,Y,Z and reduce by the normal form in P032; apply pG² to U,V,W; G³=1. The resulting matrices are exactly those displayed in P006. By P007 all kernels and cokernels in (3) are free. Therefore Hⁿ(Q) is free of ranks (1,2,2,2,1) and zero above four. Together with P020–P024, this is a cellular proof of integral torsion-freeness of S₂. The same argument applied to P026 proves it for S₁. Neither Poincaré duality nor characteristic classes has entered this argument.

**P036 — Order-four explicit cocycle vectors [CHARGED].** Define

    ε=(1,1,1),
    E=X+Y+2Z=(−1,1,0,0,−1,0,1,0),
    b=(0,−1,1)∈E⁰,
    A₀=(0,0,0,0,1,1)∈E²,
    v₀=(1,1,0,0,0,0,0,0)∈E¹.

Representatives for an integral basis of Hⁿ(Q) are

| n | representatives in Eⁿ⊕Eⁿ⁻¹ |
|---|---|
|0|(ε,0)|
|1|(E,b), (0,ε)|
|2|(A₀,v₀), (0,Z)|
|3|(1,0), (0,−V)|
|4|(0,1)|

They are cocycles by P030–P031. They are bases by (3): their horizontal restrictions are η,a,θ, and their vertical representatives are the primitive cokernel representatives 1,z,−αz,θ from P007. This proves spanning and independence integrally; the table is not just a collection of nonzero classes.

**P037 — Certificates and the pullbacks [CHARGED].** The following equalities contain the nontrivial integral checks in P036 and its pullback computation:

    (G¹−I)E=d⁰b,       N⁰b=0;
    (G²−I)A₀=d¹v₀,    N¹v₀=d⁰(0,1,1);
    N¹Z=2E+d⁰(0,1,3);
    N²(−V)=2A₀+d¹v₀;
    p(A₀)=(1,0,0).

For example (G²−I)A₀=(0,1,1,0,−1,−1)=d¹v₀, and N¹v₀=(1,1,1,1,−1,−1,−1,−1)=d⁰(0,1,1). The other identities follow by the displayed row formulas. Using (2), the pullbacks of the basis in P036 are consequently

    n=0: 1;
    n=1: η₂, 4t₂;
    n=2: a₂, 2t₂η₂;
    n=3: θ₂, 2t₂a₂;
    n=4: 4t₂θ₂.

Here every term discarded from N b was explicitly exhibited as a coboundary. This is the integral information absent from replacing E* by H*(Y) with its linear action.

**P038 — The two finite complexes in a single formula [CHARGED].** For order three use E ranks (1,3,3,1), d=0 and P026's matrices. For order four use E ranks (3,8,6,1) and P030–P031. In either case the entire quotient differential and covering map are the block matrices

    Dⁿ = [dⁿ       0       ],     Fⁿ=[I  0    ],
          [Gⁿ−I  −dⁿ⁻¹     ]         [0  Nⁿ⁻¹].

The first complex has ranks (1,4,6,4,1); the second has ranks (3,11,14,7,1). Zero-size blocks at the endpoints are omitted. The target differential is diag(dⁿ,−dⁿ⁻¹). The periodic-resolution version uses P022 and the m-fold cyclic copies described in P023; taking invariants gives exactly these finite complexes. Thus no unspecified differential, transgression, or additive extension remains to be computed.

**P039 — The cellular proof of injectivity [CHARGED].** Each pullback list in P027 and P037 consists of independent nonzero multiples of independent marked torus classes; their images are independent over ℤ. Since the representatives are integral bases, the actual πᵢ* is injective in degrees 0 through 4. In higher degrees the source is zero. This proof does not use transfer. Transfer remains an independent useful check on the result.

**P040 — Why the two cellular models are not interchangeable [FREE lemma / CHARGED application].** The order-three basis in P026 is unimodular and the cyclic action permutes its cube coordinates, so that small equivariant cube model is legitimate. The order-four lattice is L of index two in ℤ³ in the rotating coordinates of P028; treating it as the ordinary unit cubic lattice would replace the torus by an isogenous torus and change the integral calculation. Its rhombic cells record exactly this index-two issue. One may subdivide these cells equivariantly into simplices, or into an appropriate subdivided cellular model, and P020 still applies. A claim about the unmodified minimal cubical complex in the original coordinates does not supply such a subdivision or comparison.

**P040a — Compatible subdivisions [FREE lemma / CHARGED application].** For a finite polyhedral cell realization with affine attaching identifications and a finite group acting affinely on its cells, first barycentrically triangulate each polyhedral cell, compatibly on all faces: simplices are flags of faces and their vertices are the corresponding barycenters. Subdivide an n-simplex into its n+1 regions where a specified barycentric coordinate is maximal. Each region is a combinatorial n-cube: its vertices are the barycenters of all faces containing the specified vertex, indexed by subsets of the other n vertices. Its faces are obtained by deleting or adjoining one such index. Affine maps preserve face flags and barycenters, so these constructions commute with the group action and the attaching identifications. In the present examples this includes the rotation and lattice face identifications. Apply the same refinement to the product with the m-subdivided circle. This gives genuine finite cubical cochains of T⁴ with a free cellular C_m-action. Indexing cells by the preceding flags, distinguished vertex and subsets specifies the differential by ∂Iⁿ=Σ_j(−1)^{j−1}(face_{j,1}−face_{j,0}); the action permutes those indices and the norm is the sum of its m powers. Cellular subdivision comparison reduces this larger complex to the explicit smaller matrices P030–P038, compatibly with the quotient and covering maps. Thus the fully displayed polyhedral calculation also supplies the requested subdivided cubical route, without an unjustified action on the one-vertex cubical model.

## The lattices and the local stalk

**P040b — The subdivision chain map and its quotient square [FREE; Stage-5 addition accepted after delta review].** For the compatible affine subdivisions in P040a let C_* and C′_* denote the coarse and refined oriented cellular chains of the same polyhedral space. Define s:C_*→C′_* by sending an oriented k-cell to the sum of its oriented k-dimensional pieces, each with its relative orientation sign. Internal faces cancel in opposite pairs; boundary pieces give the subdivision of the original boundary, so ∂s=s∂. On each relative disc it sends the fundamental generator to the same generator. Naturality of the cellular/singular comparison therefore identifies H_*(s) with the identity of the underlying space; s* is a cohomology isomorphism in the reverse direction. Affine group elements permute the pieces and their orientation signs, so s is equivariant. For the quotient comparison assume additionally that every coarse open cell has trivial setwise stabilizer, and orient orbit cells by transport from representatives as in P020. Every refined open cell then also has trivial setwise stabilizer: an element preserving it preserves the unique coarse open cell containing it. Use the resulting coarse and refined orbit-cell CW structures on X/G. If p and p′ are their quotient maps and s_X,s_{X/G} the subdivision maps, the equation p′_#s_X=s_{X/G}p_# follows on each oriented generator by sending every refined piece to its orbit piece with the same sign. Dualizing yields s_X* p′_c*=p_c* s_{X/G}*. Together with P020a this is the actual quotient/covering naturality square, not only existence of a finer cell structure.

**P041 — Full pullback images [CHARGED].** Convert P027 and P037 through P005; replacing generators by their negatives does not change a subgroup. The full images, in the fixed original marking, are

| degree | order three | order four |
|---|---|---|
|0|ℤ|ℤ|
|1|⟨3γ,η₁⟩|⟨4γ,η₂⟩|
|2|⟨γη₁,q⟩|⟨2γη₂,q−3γη₂⟩|
|3|⟨h,ζ₁⟩|⟨2h,ζ₂⟩|
|4|3ℤvol|4ℤvol|

These are images of actual pullbacks, not chosen isomorphic sublattices. In degree two one may replace q−3γη₂ by q−γη₂ by adding 2γη₂. Relative to the invariant bases in P008, the absolute determinants of the inclusion matrices are (3,1,1,3) and (4,2,2,4).

**P042 — The line intersections [CHARGED].** In degree two for i=2, write a vector of the image as 2rγη₂+s(q−3γη₂). It is in ℤq exactly when 2r−3s=0, forcing s even, and every even s occurs. Thus the intersection is 2ℤq. For i=1 the whole invariant lattice is present. The other intersections follow immediately by the independent coordinates of P041:

| degree | order three | order four |
|---|---|---|
|1|3ℤγ|4ℤγ|
|2|ℤq|2ℤq|
|3|ℤ(γuw)|2ℤ(γuw)|
|4|3ℤvol|4ℤvol|

For clarity, expressions such as “3ℤγ / 4ℤγ” in a two-column description compare the two caps; they do not denote a quotient of these two subgroups.

**P043 — The precise local geometric hypothesis [FREE lemma / CHARGED application].** Fix the projection f=f_ℓ specified in P001a, and let p be one of the two base points upstairs. The construction supplies a faithful action of the base group Γ by orientation-preserving hyperbolic isometries on the upper half-plane ℍ, proper discontinuity, and the specified cyclic stabilizer H=Stab(p)=C_m with its specified affine generator g on T. The total open space is (ℍ×T)/Γ with this affine action on the torus; the closed-family projection agrees with this quotient projection near the finite points for every ℓ. These are geometric inputs from the construction, not consequences of the abstract order of H.

The reusable precise-invariance argument requires a properly discontinuous action on a locally compact Hausdorff space and a finite stabilizer H. Choose a relatively compact neighborhood W of p. Proper discontinuity leaves only finitely many k with k cl(W)∩cl(W) nonempty. For each such k∉H, separate p and kp by disjoint neighborhoods O_k and O'_k; replace W by its intersection with O_k and k⁻¹O'_k. The resulting neighborhood U₀ has kU₀∩U₀ empty for these k. All other k outside the finite list remain excluded because U₀⊂W. The finite intersection U₁=⋂_{h∈H}hU₀ is H-invariant and still precisely invariant: kU₁∩U₁ is empty for k∉H. Start W inside any prescribed neighborhood, so these choices are cofinal. In the hyperbolic setting choose a sufficiently small open geodesic disc U about p inside U₁. It is H-invariant since H fixes p and acts isometrically.

For V=U/H the induced map into the base quotient is an open embedding, and the total quotient gives a homeomorphism over V

    f⁻¹(V) ≅ (U×T)/H.

To prove it, the product-to-total-quotient map is continuous and open. If two points over U have equal images, their base coordinates differ by some k∈Γ, and precise invariance forces k∈H; their torus coordinates differ by its specified action. Thus the induced H-quotient map is injective. Any point lying over the image of U has a representative with base coordinate in U by applying a suitable group element, so the map is surjective. An open continuous bijection is a homeomorphism. At p its fibre is ({p}×T)/H=T/H. This is a diagonal quotient, not the product (U/H)×(T/H).

**P043a — Effective rotations and the noncentral fibre [FREE lemma / CHARGED application].** A hyperbolic isometry fixing p commutes with exp_p and has orthogonal differential at p; orientation preservation makes that differential a rotation. The representation of H on T_pℍ is faithful: an isometry with identity differential fixes every exp_p(v), and the hyperbolic exponential covers ℍ, so it is the identity; faithfulness of the group action then makes the element 1. A nonidentity plane rotation fixes no nonzero vector. Hence no nonidentity element of H fixes a point of U−{p}. Precise invariance excludes every group element outside H there as well. The fibre over a noncentral point, after choosing its lift z∈U−{p}, is consequently T via x↦[(z,x)]. Faithful orientation-preserving isometries and the specified cyclic stabilizers are used essentially in this deduction; proper discontinuity alone would not supply it.

**P043b — Literal finite fibres and the closed-family square [CHARGED; Stage-5 addition accepted after delta review].** Write p₁=c√−1, c=√3(1+√2), and p₂=√−1 in the native upper half-plane. Write aᵢ for the specified generators of Γ=C₃*C₄. The base construction identifies Stab(pᵢ)=⟨aᵢ⟩, with [k]↦aᵢᵏ identifying C_i with that stabilizer, and its torus action is ρᵢ of P002a. These are the specified stabilizer and generator inputs in P043, not new hypotheses of a cohomology conclusion. The matrices defining the action lie in PSL₂(ℝ), so their Möbius maps are orientation-preserving hyperbolic isometries; faithfulness and proper discontinuity are the established base inputs.

Let O=(ℍ×T)/Γ, q_O its quotient map, b:ℍ→B°_open=ℍ/Γ the base quotient, j_B:B°_open→B its open inclusion into the compactified base, and j_ℓ:O→X_ℓ the open gluing inclusion. The construction gives f_ℓj_ℓ=j_B pr_O, where pr_O(q_O(z,x))=b(z). This is the open-gluing projection input of the cusp-fibre text N42, together with its compactified-base input N40. For U sufficiently small about pᵢ, disjoint from the cusp attaching end, the resulting chart χ_{ℓ,i,U}:(U×T)/C_i→f_ℓ⁻¹(j_Bb(U)) sends [(z,x)] to j_ℓq_O(z,x), with its displayed base value. P043 proves bijectivity and openness. Its restriction gives

    φ_{ℓ,i}:Sᵢ→F_{ℓ,i}:=f_ℓ⁻¹{j_Bb(pᵢ)},
    φ_{ℓ,i}(πᵢ(x))=j_ℓq_O(pᵢ,x).

The formula is independent of x in its C_i-orbit; quotient equality is exactly that orbit relation by the known stabilizer. The compact-to-Hausdorff criterion or the chart proves it is a homeomorphism. If j_U:Sᵢ→(U×T)/C_i is [x]↦[(pᵢ,x)], and ι_U:F_{ℓ,i}→f_ℓ⁻¹(j_Bb(U)) is literal inclusion, then χ_Uj_U=ι_Uφ_{ℓ,i}. For U′⊂U, χ_U k_{U′U}=incl χ_{U′}, where k_{U′U}[(z,x)]=[(z,x)]. Both equations hold on representatives. These identify the exact fibre and every projection and shrinking map for every integer ℓ.

**P043c — Verification of the specified stabilizers [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** The FREE free-product centralizer statement is as follows. If A and B are groups, 1≠a∈A, and j_A:A→A*B is the factor inclusion, then C_{A*B}(j_A(a))=j_A(C_A(a)). To prove it, consider w outside the factor A and write w=a₀u a₁ with a₀,a₁∈A and u a nonempty reduced word beginning and ending in B. The element a₁aa₁⁻¹ is nonidentity in A. Hence a₀u(a₁aa₁⁻¹)u⁻¹a₀⁻¹ retains B syllables in reduced form and cannot equal a. Thus no such w centralizes a. For w∈A, commutation is precisely commutation in A, since the factor inclusion is injective. This proves the equality; swapping the two factors gives the corresponding statement for B.

For the CHARGED application, put c=√3(1+√2), as in P043b. The second base generator is represented by [[cos(π/4),sin(π/4)],[−sin(π/4),cos(π/4)]], fixing √−1; the first by [[1/2,c√3/2],[−√3/(2c),1/2]], fixing c√−1. Substitution in (az+b)/(cz+d) proves these fixed-point equalities. Their orders in the faithful Γ=C₃*C₄ action are respectively four and three. Proper discontinuity makes each point stabilizer finite. By P043a it embeds faithfully in the plane rotation group, so it is abelian. An element fixing pᵢ therefore commutes with aᵢ. Applying the FREE centralizer statement to that cyclic factor puts it in the factor itself; the reverse inclusion follows from the fixed-point equality. Thus Stab(pᵢ) is exactly the specified cyclic factor. Its torus action is ρᵢ by the defining images of the two Γ-generators, giving the stabilizer identification used in P043b.

**P044 — Retraction onto the exceptional fibre [FREE lemma / CHARGED application].** Use an H-invariant Riemannian metric and a radius below the normal-coordinate radius. In the present case the hyperbolic metric already is invariant. Define

    r_s(exp_p(v))=exp_p((1−s)v),     0≤s≤1.

An isometry fixing p intertwines exp_p with its derivative, so r_s commutes with H. It fixes p and preserves every smaller concentric disc. More generally, any H-equivariant strong contraction of U to an H-fixed p descends under the diagonal action on U×F by

    [(z,x)] ↦ [(r_s(z),x)].

This is a strong deformation retraction onto ({p}×F)/H=F/H. Its continuity follows from quotient descent: the orbit quotient is open, hence its product with the interval is a quotient map. Apply this with F=T to obtain a homotopy equivalence S=T/H→(U×T)/H, compatibly for all smaller invariant discs.

**P044a — Separation and local manifold hypotheses [FREE lemma / CHARGED application].** A finite free smooth action on a Hausdorff second-countable smooth manifold has a Hausdorff second-countable manifold quotient. For the local charts, shrink around a point until its distinct translates are disjoint as in P003; each chart then maps homeomorphically to an open quotient chart. The quotient is Hausdorff because two distinct finite orbits have disjoint neighborhoods, whose finitely many translates give disjoint invariant neighborhoods. Images of a countable basis form a countable basis because the orbit map is open. For metrizability start with a compatible metric d and replace it by d_H(x,y)=Σ_{h∈H}d(hx,hy); this is invariant and has the same topology. The finite-orbit metric d̄([x],[y])=min_{h∈H}d_H(x,hy) induces the quotient topology. The Euclidean charts give local contractibility. Here H acts freely on T by P003, so it acts freely on U×T even at p. Thus S is a compact four-manifold and (U×T)/H a six-manifold; both are Hausdorff, second countable, metrizable and locally contractible, in particular paracompact. Compactness of the open disc is neither asserted nor needed.

**P044b — Quotient contraction constructors and shrinking squares [FREE; Stage-5 addition accepted after delta review].** In the hypotheses of P044 define Q_U=(U×F)/H and Q_F=F/H. The maps are R_U:Q_U→Q_F, R_U[(u,x)]=[x], and j_U:Q_F→Q_U, j_U[x]=[(p,x)]. Their representative maps are continuous and constant on orbits, so quotient descent supplies continuous maps. Define H_U:I×Q_U→Q_U by H_U(s,[(u,x)])=[(r_s(u),x)]. The map id_I×q_U is an open surjection and hence a quotient map, so descent proves joint continuity. Its endpoint equations are H_U(0,−)=id and H_U(1,−)=j_UR_U; it fixes j_U(Q_F), and R_Uj_U=id.

If W⊂U is H-invariant, contains p and is preserved by every r_s, give it the subspace action and restricted contraction. Define k:Q_W→Q_U by k[(w,x)]=[(w,x)]. Then k j_W=j_U, R_Uk=R_W and H_U∘(id_I×k)=k∘H_W, all by evaluation on representatives. The last equality is the naturality square for homotopies; mere preservation of the subset would be weaker. Through P043b these are also the shrinking squares for the actual inverse-image neighborhoods and their literal central-fibre inclusions.

**P045 — Higher-direct-image stalks as sheaf-cohomology colimits [FREE].** In this paragraph write Hʳ_sh for sheaf cohomology. For any continuous f:X→B, the constant sheaf ℤ_X and b∈B, one has

    (Rʳf_*ℤ_X)_b ≅ colim_{V∋b} Hʳ_sh(f⁻¹V;ℤ_X|_{f⁻¹V}).

Indeed take an injective resolution of ℤ_X. Its restriction to an open inverse image computes that open set's sheaf cohomology: restriction preserves injectives since its left adjoint, extension by zero for an open inclusion, is exact. Take the stalk of the pushed-forward complex. Exactness of filtered colimits of abelian groups commutes this neighborhood colimit with cohomology, giving the formula. Restriction to the fibre induces the canonical map from this colimit to fibre sheaf cohomology. This is the higher-direct-image presheaf description of [Stacks Project, Lemma 20.7.3, tag 01E4](https://stacks.math.columbia.edu/tag/01E4), applied to constant integer ring sheaves. The formula at this generality is about sheaf cohomology.

**P045a — Natural comparison with singular cohomology [FREE].** For locally contractible metrizable spaces there is a natural isomorphism Hʳ_sh(Z;ℤ_Z)≅Hʳ_sing(Z;ℤ), compatible with pullback along continuous maps between such spaces. These spaces satisfy the usual Hausdorff and paracompact hypotheses. The relevant Bredon reference is *Sheaf Theory*, second edition, III §1, not II.10. A precise stronger statement is [Sella, *Comparison of sheaf cohomology and singular cohomology*, theorem on page 2](https://arxiv.org/pdf/1602.06674#page=2): semi-local contractibility suffices for the natural isomorphism for any abelian coefficient group and every r≥0. Semi-local contractibility means that every open U is covered by open W⊂U for which W→U is homotopic to a constant map; local contractibility implies this condition. We use this standard comparison theorem on the cofinal inverse images and on the fibre, whose hypotheses P044a verifies. Naturality identifies sheaf restriction to the fibre with singular pullback along its inclusion.

**P045b — Cofinal lift-and-kill criterion [FREE].** Suppose for every neighborhood V of b there is a smaller neighborhood W for which the restriction Hʳ_sh(f⁻¹W)→Hʳ_sh(f⁻¹{b}) is bijective. Then the canonical map of P045 from the stalk to fibre cohomology is bijective. Every fibre class lifts on one such W, proving surjectivity. If a class representing a germ on f⁻¹V restricts to zero, choose such W⊂V; injectivity there makes the restricted representative zero, hence the original germ is zero. This proves injectivity. Equivalently one may establish the restriction bijectivity in singular cohomology after the natural comparisons of P045a. This argument uses no proper-base-change or constructibility assumption.

**P045c — Application to both finite points [CHARGED].** The images of the discs in P043 form a neighborhood basis: lift any neighborhood of [p] to an invariant open neighborhood of p, then shrink the disc radius. On each inverse image P044 identifies inclusion of the fibre as a homotopy equivalence. P044a and P045a turn that singular-cohomology isomorphism into the sheaf restriction isomorphism. Applying P045b gives, for every framing ℓ and every r≥0,

    (Rʳ f_ℓ*ℤ)_[pᵢ] ≅ Hʳ(Sᵢ;ℤ).

For r=0 the same statement also follows directly from connectedness and constant sections; for positive degrees it is the higher-direct-image criterion above. Cusp framing leaves the local charts unchanged and therefore leaves this identification valid. The point stalk is finitely generated by either cohomology calculation; local constructibility, if desired, follows afterward from this and the finite-rank local system on the punctured disc.

**P045d — Arbitrary-map sheaf restriction and degree-zero normalization [FREE; Stage-5 addition accepted after delta review].** For any continuous a:Z→Y and abelian group A, inverse image of sheaves of abelian groups is exact and a⁻¹A_Y=A_Z canonically. Choose injective resolutions A_Y→I_Y and A_Z→I_Z. The augmented complex a⁻¹I_Y is exact; the resolution comparison lemma gives a chain map a⁻¹I_Y→I_Z extending the coefficient identification, unique up to chain homotopy. The composite Γ(Y,I_Y)→Γ(Z,a⁻¹I_Y)→Γ(Z,I_Z) induces a_sh*:Hʳ_sh(Y;A)→Hʳ_sh(Z;A), independent of comparison choices. Composition and identity laws follow from comparison uniqueness. This construction requires no closed-map, finite-fibre or separation hypothesis. In degree zero it is precisely composition of locally constant functions with a, since degree-zero cohomology of the resolution is Γ(A).

Apply this construction to each fibre inclusion i_V:f⁻¹{b}→f⁻¹V. Functoriality gives i_W*∘res_{VW}=i_V* when W⊂V. Thus these maps form a compatible cocone and induce ev_bʳ:colim Hʳ_sh(f⁻¹V;A)→Hʳ_sh(f⁻¹{b};A). Compose with P045's canonical stalk-colimit isomorphism to define canonical evaluation in every degree. At r=0 it sends the germ of a locally constant function to its restriction to the fibre. For a closed inclusion with finite fibres this agrees with the existing construction using injectives preserved by pushforward: both extend the same coefficient restriction, so comparison uniqueness identifies their derived maps. This is the required compatibility with the positive-degree closed-fibre evaluation used in P045b.

**P045e — Full naturality and coefficient normalization of the comparison [FREE; Stage-5 addition accepted after delta review].** For a locally contractible metrizable Z and any abelian A, denote the natural comparison of P045a by Θ_Zʳ:Hʳ_sh(Z;A)→Hʳ_sing(Z;A). The degree-zero map sends a locally constant function to the singular zero-cocycle with that value at each vertex; local path connectedness implies the inverse cocycle is locally constant. For every continuous a:Z→Y between such spaces and every r≥0, its precise naturality is

    Θ_Zʳ a_sh* = a_sing* Θ_Yʳ.

Here a_sh* is P045d's unrestricted inverse-image construction. To see the compatibility, use the augmented sheaf complex of local singular cochains in the sheaf/singular comparison: local contractibility makes its augmentation a local quasi-isomorphism; the acyclic-resolution comparison in the natural theorem cited in P045a computes sheaf cohomology. Precomposition of singular simplices gives the map over a and preserves the augmentation. Comparing the resulting resolutions with injective resolutions produces this square, since the maps extending the same augmentation are homotopic. This is the naturality asserted by Sella's theorem in P045a; it is not inferred from a theorem whose maps are restricted to finite closed maps. Fix one common ambient universe containing the spaces, their opens, the singular-simplex indexing sets and the chosen sheaf resolutions. For a specified abelian-group isomorphism ι:A→A′, postcomposition gives a natural isomorphism of singular cochain complexes, and ι induces an isomorphism A_Z→A′_Z of constant sheaves. Comparison of injective resolutions gives the corresponding sheaf-cohomology isomorphism. All augmentation and pullback maps commute with ι, so

    Θ_{Z,A′}ʳ H_shʳ(ι)=H_singʳ(ι) Θ_{Z,A}ʳ.

In particular this applies to the canonical isomorphism from ℤ to the chosen copied integer group in the same ambient universe. Coefficient replacement here asserts no equivalence between categories of all objects of different sizes.

**P046 — Nearby restriction is the covering pullback [FREE lemma / CHARGED application].** In any diagonal quotient chart with an equivariant contraction as in P044 and with H acting freely on U−{p}, choose z∈U−{p} and the slice i_z:F→(U×F)/H. The retraction R:(U×F)/H→F/H satisfies R∘i_z(x)=[x], the quotient map π:F→F/H. If j:F/H→(U×F)/H is the central inclusion, R∘j=id and j∘R is homotopic to id. Therefore j* is an isomorphism with inverse R*, and i_z*∘(j*)⁻¹=i_z*R*=π*. This proves the naturality assertion without an inference from group ranks.

Apply it to F=T, using P043a for freeness away from p. The contractions preserve smaller concentric discs, so the identity passes through the neighborhood colimit to germs. By P045a it is also the sheaf restriction identity. Changing the chosen lift acts by g*, and π* has invariant image. The punctured disc quotient has monodromy g* or its inverse according to loop orientation, with the same invariant lattice. Thus the stalk map to nearby invariant cohomology is exactly the injective πᵢ* computed in P041, with the extension conditions P042.

**P046a — The actual nearby-unit map and its image [FREE lemma / CHARGED application; Stage-5 addition accepted after delta review].** In an invariant cone chart let V=U/H and V×=V−{[p]}. Put Fʳ=Rʳf_*ℤ and let j:V×→V. A germ of Fʳ at [p] restricts to germs of sections on punctured neighborhoods via the unit Fʳ→j_*j⁻¹Fʳ. On each punctured disc the chosen lift identifies sections with Hʳ(T)^H: lift to its connected universal strip, where a locally constant section is constant, and invariance under the strip deck generator is precisely H-invariance. The radial marking identifies restriction under shrinking with the identity on this subgroup. Thus the target stalk is canonically Hʳ(T)^H. Denote the resulting unit-stalk map by sp_{ℓ,i}ʳ.

Let ε_{ℓ,i}ʳ:(Fʳ)_[pᵢ]→Hʳ(Sᵢ) be canonical fibre evaluation followed by Θ_{F_{ℓ,i}}ʳ and φ_{ℓ,i}*. For a class a∈Hʳ(Sᵢ), the germ representing (ε_{ℓ,i}ʳ)⁻¹(a) is represented in the chart by Θ_{f⁻¹V}^{−1}(χ_U⁻¹)*R_U*a. Its value at a noncentral slice is πᵢ*a by P046 and P045e. Hence, if inc denotes inclusion of invariants,

    inc sp_{ℓ,i}ʳ = πᵢ* ε_{ℓ,i}ʳ.

Changing the lift z to h z changes a slice map by i_{hz}=i_z∘ρ(h)⁻¹, so evaluation changes by (ρ(h)⁻¹)*; it fixes the displayed image. The compatibility squares P043b and P044b show that this equality is independent of the representing radius and gives the actual germ map. Its range is exactly P041 and its kernel is zero by P039, after the stated identifications. The cofinal argument is not an evaluation of an arbitrary germ at one fixed distant point: it first restricts representatives to their punctured neighborhoods and then uses the compatible invariant-section coordinates.

**P047 — Mathematical comparison of the two routes [FREE/CHARGED separation].** The manifold route uses the particular presentation and lattice calculations together with general UCT, duality, perfect pairings, transfer, and the characteristic-class parity formula. It is short once those general theorems are available. The cellular route uses the general free-cellular-quotient comparison P020, elementary prism cochains and the explicit subdivision homotopy P024–P024b, and the two particular finite cell decompositions P026 and P028–P031. Its integer reductions and cocycles are completely specified. It avoids duality, intersection forms, transfer, Chern classes, Stiefel–Whitney classes, and the Wu formula. Both need the same separate local-chart and cofinal-stalk argument P043–P046. The phrase “one general comparison theorem” is accurate for the substantial cohomology comparison in the cellular route; it does not mean the geometric realization of the cells and their marked map can be omitted. Those particular realizations have been proved here and must remain part of any translation of the argument.

**P048 — Corrections and boundary of the result [CHARGED].** The table in the paper is correct. Its full order-four degree-two image requires the basis in P041, and its “primitive second generator” wording should be read only as a statement about the common line, as explained in P018. Its cellular remark needs a free equivariant cell structure, hypercohomology of the cochain complex, and a finite reduction of the infinite periodic resolution; P019–P038 supply those steps. The stalk identification uses the actual local quotient geometry of P043–P044a, including the faithful orientation-preserving base action and the closed-family agreement, and the natural sheaf comparison of P045–P045c. Proper discontinuity alone is not substituted for these hypotheses. The two finite-point extension conditions admit 12ℤγ, 2ℤq and 2ℤ(γuw) simultaneously. As specified in P001a, the cusp fibre and gluing of global sections remain separate; the full global-sections assertion is not proved here.
**P048a — Finite extension subgroups in regular-section coordinates [CHARGED; Stage-5 addition accepted after delta review].** For b=1,2,3 let 𝓡_b=Γ(B_reg,Rᵇf_ℓ*ℤ). The established regular evaluation map ev_reg:𝓡_b→Hᵇ(T)^Γ is defined by pulling a section to the connected regular cover and taking its constant value, using canonical fibre evaluation and the specified torus identification. This is the actual regular local-system comparison, not an arbitrary isomorphism with a rank-one group. Define τ_b to be ev_reg with its range written as L_b, where L₁=ℤγ, L₂=ℤq and L₃=ℤh inside Hᵇ(T). P004a's period identity identifies these cup-product coordinates with the existing UCT homology-dual coordinates, including the specified coefficient copy. Equivalently τ_b(s)=n e_b, where n is the existing regular integer coordinate and (e₁,e₂,e₃)=(γ,q,h).

For every sufficiently small cone disc U, with V×=j_Bb(U)−{b_i}, the precise regular-to-local equation is

    inc ν_Uᵇ(s|V×)=τ_b(s)  for every s∈𝓡_b.

Both sides evaluate the same pulled-back section in the same torus and coefficient marking. Its value on the connected regular cover is constant, and restriction to the lifted punctured disc preserves that value. This proves the equation, including its compatibility with smaller discs.

Define E_{i,b}={s∈𝓡_b:τ_b(s)∈im(inc sp_{ℓ,i}ᵇ)}. These are the actual finite-point extension subgroups. If a regular section extends across b_i, the germ of the extension maps under the unit to its regular restriction, so the displayed equation gives membership. Conversely, membership supplies a germ in the source of sp with the same image as the regular restriction. Choose a neighborhood representative of that germ. Equality in the target stalk is equality of the punctured-neighborhood sections after shrinking; thus this representative extends the given regular section near b_i. P046a identifies this unit with πᵢ*. P042 therefore gives τ₁(E_{1,1})=3ℤγ, τ₁(E_{2,1})=4ℤγ, τ₂(E_{1,2})=ℤq, τ₂(E_{2,2})=2ℤq, τ₃(E_{1,3})=ℤh and τ₃(E_{2,3})=2ℤh. Since τ_b is injective, it preserves intersections, which are 12ℤγ,2ℤq,2ℤh. These are precisely the two finite-point conditions. For extension at the cusp the separate inputs are the cusp-fibre decomposition N48 (literal stalk) and N52 (unit equals actual specialization); global gluing remains a later input.

