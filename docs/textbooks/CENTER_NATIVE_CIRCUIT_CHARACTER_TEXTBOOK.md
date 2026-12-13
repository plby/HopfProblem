Model: Codex (GPT-6). Reasoning effort: xhigh.

# CENTER_NATIVE_CIRCUIT_CHARACTER — accepted canonical ordinary mathematical proof

2026-10-22. Accepted after DIFFERENT independent mathematical review, whose verdict is **ACCEPT WITH LISTED CORRECTIONS**, with all three numbered corrections incorporated.

Original draft: [CENTER_NATIVE_CIRCUIT_CHARACTER_TEXTBOOK_DRAFT.md](CENTER_NATIVE_CIRCUIT_CHARACTER_TEXTBOOK_DRAFT.md), SHA-256 `11aa93d21b8c5a354437cf2817c7677f7d6ce512f139d65d572881bd63f5a6eb`.
Independent review: [CENTER_NATIVE_CIRCUIT_CHARACTER_TEXTBOOK_REVIEW.md](CENTER_NATIVE_CIRCUIT_CHARACTER_TEXTBOOK_REVIEW.md), SHA-256 `1d11dc4a0d02a555fd22e72531db6b2b3068ee887805525eff21621b7b50bb39`.

Corrections incorporated:

1. **Review §2.1, P002:** distinguish the horoball parameter from the cap cutoff and specify the inverse shear in the attachment.
2. **Review §2.2, P013:** verify freeness of singular chains, the degree-zero augmentation, and the vanishing of the required extension groups. P013a makes the separate topological and cohomology comparisons explicit.
3. **Review §2.3, P019–P020c:** include the exact conservation statement and the replacement of transfer detection at every framing by transfer at zero. Preserve the stronger numbered forward and comparison statements independently.

Also incorporated are the review §4 clarification that forward-ledger N27 is CHARGED, and the optional conditional supplier of the section hypothesis in review §6, now P018a–P018i. Its local comparison and cusp-lifting hypotheses remain explicit; it is not an unconditional proof of that hypothesis. Consistency edits in P001 and P014 distinguish this supplier from the primary theorem. No numbered correction or optional proposal is rejected. Original paragraph labels P001–P020 are retained; additional material has lettered sublabels. The draft remains unchanged as a separate artifact. Its pending-review status is superseded by this acceptance header. Acceptance concerns ordinary mathematics only; it asserts neither completed formalization nor acceptance of a later formal specification.

# The native circuit from the fundamental-group character

**P001 — Scope and conventions.** This is the canonical replacement proof of the six implications
\[
 W4\longrightarrow W3\longrightarrow W2\longrightarrow W1
       \longrightarrow W2\longrightarrow W3\longrightarrow W4.
\]
The backward implication from W2 uses simple connectivity. The paper's requirement to prove that implication from transfer alone is retired by the owner's decision of 2026-10-21. The primary theorem below is conditional on the explicitly stated homology and nontrivial-section inputs. The optional argument P018a–P018i supplies the latter from explicit local lifting hypotheses. Neither the homology input nor a complex atlas is constructed here. FREE means independent of the native construction; CHARGED means a statement about that construction. All homology and cohomology groups have integral coefficients. Simple connectivity includes nonemptiness and path connectedness. Paragraph labels belong to this document; labels in other documents retain their meanings. Exact formal source locators and the declaration inventory are confined to the companion decomposition, §3.

**P002 — The fixed family [CHARGED existing input].** Fix the horoball parameter \(R=1/2\) and the native toric cap \(N_0=Y_{|t|<1}/\overline\Lambda\). For each integer \(\ell\), let \(X_\ell\) be the quotient of the native open center and \(N_0\) identifying \(\operatorname{cuspEnd}(a,r)\) with \(\operatorname{collar}(s_\ell^{-1}(a),r)\), for \(a\) in the native cusp mapping torus and \(0<r<1\), where \(s_\ell\) is the native framing shear. Let \(f_\ell:X_\ell\to B\) be its continuous native projection to the compactified base. These are the already constructed topological spaces and maps, not spaces defined by their desired invariants. The base is homeomorphic to \(S^2\). Every \(X_\ell\) is path connected, compact, Hausdorff and second countable. The zero member is a smooth manifold without boundary of real dimension six. We use the following established native fundamental-group results, with the basepoint \(x_\ell\) supplied by the gluing:
\[
 \chi_\ell:\pi_1(X_\ell,x_\ell)\twoheadrightarrow
       \mathbb Z/|12\ell-1|\mathbb Z,\qquad X_0\text{ is simply connected}.                 \tag{1}
\]
Only surjectivity of the displayed character is assumed; no assertion that it is an isomorphism is needed. These are inputs from the native cap and van Kampen construction. Neither an old analytic threefold nor a comparison to one is an input.

**P003 — Arithmetic worlds [CHARGED].** The fixed finite charges are \(1,-1\). Put
\[
 p_\ell=12\ell-1,\qquad
 R_\ell=\begin{pmatrix}3&-1\\4&-1-4\ell\end{pmatrix}.
\]
Define W4 by \(|p_\ell|=1\), and W3 by invertibility of \(R_\ell\) over \(\mathbb Z\). Its determinant is \(3(-1-4\ell)+4=1-12\ell=-p_\ell\). A square integral matrix is invertible over the integers exactly when its determinant is \(1\) or \(-1\): necessity follows by taking determinants of an inverse, and sufficiency follows from the adjugate identity. If \(|12\ell-1|=1\), then \(12\ell-1=-1\) or \(12\ell-1=1\). The first gives \(\ell=0\); the second gives \(12\ell=2\), impossible for an integer. Conversely \(p_0=-1\). Thus
\[
                 W4(\ell)\ \Longleftrightarrow\ \ell=0
                  \ \Longleftrightarrow\ W3(\ell).                         \tag{2}
\]
Also \(p_\ell\ne0\): otherwise \(12\ell=1\). In particular the cyclic group in (1) has a positive modulus.

**P004 — Cyclic quotients of a simply connected space [FREE lemma].** Let \(X\) be any simply connected space, \(x\in X\), and \(n\geq0\) an integer. Interpret \(\mathbb Z/0\mathbb Z\) as \(\mathbb Z\). If there is a surjective group homomorphism
\(\pi_1(X,x)\to\mathbb Z/n\mathbb Z\), then \(n=1\).
Indeed every based loop represents the identity in \(\pi_1(X,x)\). Its image is therefore zero. Surjectivity makes every residue zero, in particular \([1]=[0]\), so \(1\in n\mathbb Z\). Write \(1=nk\) with \(k\in\mathbb Z\). This excludes \(n=0\), and for positive \(n\) implies \(n=1\). No finiteness, manifold, covering-space, local-connectivity or finite-generation hypothesis was used. More generally the image of a trivial group under any surjective homomorphism is a trivial group; the only additional fact here is the characterization of a trivial cyclic quotient.

**P005 — Simple connectivity detects the framing [CHARGED].** If \(X_\ell\) is simply connected, apply P004 to (1) to obtain \(|p_\ell|=1\); P003 gives \(\ell=0\). Conversely (1) gives simple connectivity at zero. Hence
\[
             X_\ell\text{ simply connected}\quad\Longleftrightarrow\quad\ell=0.       \tag{3}
\]
This argument neither exhibits torsion in first homology nor invokes an Ext group. A cyclic quotient alone would not exhibit such torsion: \(\mathbb Z\) surjects onto every finite cyclic group. The simple-connectivity assumption is exactly what permits P004.

**P006 — Recognition input [CHARGED hypothesis and existing theorem].** Assume
\[
                         H_k(X_0)=0\quad(2\leq k<6).                         \tag{H}
\]
The existing native recognition argument gives a homeomorphism \(X_0\cong S^6\) under (H) and P002. More explicitly, first homology vanishes by simple connectivity; top homology is infinite cyclic by the already proved fundamental-class theorem for closed simply connected manifolds. The remaining hypotheses of the existing smooth six-dimensional recognition argument are precisely the compactness, separation, countability and smooth structure in P002 and these homology groups. We retain that recognition theorem and its proof unchanged. In particular we do not assume a new Poincaré-duality theorem or replace the existing Morse-theoretic proof. This paragraph specifies an existing theorem being consumed, rather than giving another proof of recognition. Top homology is already derived at the inspected revision and is not an additional hypothesis in (H).

**P007 — The topological world [CHARGED application of FREE topology].** Define W1 for \(X\) to mean that a homeomorphism \(X\cong S^6\) exists, where \(S^6\) is the unit sphere in \(\mathbb R^7\) with its usual topology. The sphere is simply connected: the complements of two antipodal points are contractible open sets, their intersection is path connected, and van Kampen gives the trivial fundamental group. This is also [Hatcher, *Algebraic Topology*, Proposition 1.14](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). A homeomorphism carries paths and endpoint-fixed homotopies in both directions. Thus W1 implies simple connectivity. Combining P005 with P006 gives
\[
                         W1(X_\ell)\quad\Longleftrightarrow\quad\ell=0.              \tag{4}
\]
The forward implication uses no homology hypothesis; the reverse uses (H).

**P008 — An arbitrary auxiliary predicate [CHARGED family application].** Let \(Q_\ell\) be any predicates, and suppose \(Q_0\) is proved. Define
\[
              W2_Q(\ell):=(X_\ell\text{ simply connected})\ \land\ Q_\ell.
\]
Then
\[
                            W2_Q(\ell)\quad\Longleftrightarrow\quad\ell=0.            \tag{5}
\]
For the forward direction discard the second conjunct and use P005. For the reverse substitute \(\ell=0\), use simple connectivity from (1), and use the supplied proof of \(Q_0\). There is no premise about \(Q_\ell\) at any nonzero integer. This is elementary substitution into (3), not a new general-purpose construction.

**P009 — The six arrows [CHARGED theorem].** Under P002, (H), and \(Q_0\), all six implications in P001 hold with W2 interpreted as \(W2_Q\). Here are their individual proofs, in the order of the existing circuit statement.

1. W4 implies W3 by (2).
2. W3 gives \(\ell=0\) by (2), and P008 then gives W2.
3. W2 gives simple connectivity; P005 gives \(\ell=0\); P006 gives W1.
4. W1 gives simple connectivity by P007, and P005 gives \(\ell=0\). Substitution of the proof of \(Q_0\) supplies W2.
5. W2 gives simple connectivity by its first conjunct; P005 and (2) give W3.
6. W3 implies W4 by (2).

Thus each world holds exactly at zero. In arrow 4 recognition is needed to establish W1 at zero as part of the equivalence, but a supplied W1 homeomorphism already suffices for that arrow's forward proof. In arrow 5 the second conjunct is never used. These distinctions prevent either a hidden transfer-only argument or circular use of the circuit to obtain its hypotheses.

**P010 — The precise omitted assertion [FREE logical distinction].** Nothing in P008–P009 proves
\(Q_\ell\Rightarrow\ell=0\). For example, choose every \(Q_\ell\) to be true. All the hypotheses and all the conclusions of P008 remain valid, while the proposed assertion fails at \(\ell=1\). This is a counterexample to that inference for arbitrary predicates, not a counterexample to any independent theorem about the actual Leray maps. For those maps we neither prove nor require transfer-only detection. Its previously established proof may be retained as an independent theorem with its own stronger premises.

**P011 — Literal Leray data [CHARGED existing input; FREE conventions].** Use the integral Leray spectral sequence of the actual projection in P002. Write its page groups as \(E_r^{a,b}(\ell)\), with \(a,b\geq0\), and set groups outside the first quadrant equal to zero. The differential is
\[
 d_r^{a,b}:E_r^{a,b}\longrightarrow E_r^{a+r,b-r+1},\qquad E_{r+1}=H(E_r,d_r).
\]
Its total groups are constant-sheaf cohomology \(H^n(X_\ell;\mathbb Z)\). Convergence supplies a finite exhaustive filtration of each total group with successive quotients the stable terms of that total degree. The established base cohomological-dimension theorem gives \(E_2^{a,b}=0\) for \(a\geq3\). Define the actual maps
\[
 d_{\ell,0}=d_2^{0,1},\quad d_{\ell,1}=d_2^{0,2},\quad d_{\ell,2}=d_2^{0,3},
\]
and the raw transfer predicate
\[
 T_\ell:=\operatorname{Bijective}(d_{\ell,0})\land
          \operatorname{Bijective}(d_{\ell,1})\land d_{\ell,2}\ne0.              \tag{6}
\]
Here zero means the zero homomorphism. No coordinate or middle-column vanishing is part of this definition. The words “raw” and “normalized” distinguish whether coordinates are supplied, not different maps or different cohomology theories.

**P012 — The needed edge calculation [FREE existing spectral-sequence reasoning].** Consider any first-quadrant spectral sequence with the convergence and three-column support specified in P011. Zero groups stay zero on later pages, since their homology is zero. For \(r\geq3\), a differential starting in columns zero through two has target outside those columns; one ending in them has source in a negative column. Thus all later differentials vanish and \(E_3=E_\infty\), through the specified page identifications. At the five positions relevant here, the homology definition gives

| Position | Stable term | Total degree |
|---|---|---:|
| \((0,1)\) | \(\ker d_2^{0,1}\) | 1 |
| \((2,0)\) | \(\operatorname{coker} d_2^{0,1}\) | 2 |
| \((0,2)\) | \(\ker d_2^{0,2}\) | 2 |
| \((2,1)\) | \(\operatorname{coker} d_2^{0,2}\) | 3 |
| \((0,3)\) | \(\ker d_2^{0,3}\) | 3 |

There is no incoming differential at column zero and no outgoing one at column two, which proves each kernel or cokernel identification. If the total groups in degrees 1, 2 and 3 are zero, every subgroup in each corresponding filtration is zero and so every successive quotient is zero. The displayed kernels and cokernels are therefore zero. The first two maps are injective and surjective; the third is injective. If its source has a nonzero element \(a\), its value cannot be zero, since injectivity would give \(a=0\). The third map is consequently nonzero. This argument does not need a vanishing middle column, rank-one coordinates, or degree-four total vanishing. It proves the implication from total vanishing to (6); without further premises it proves no converse.

**P013 — Low-degree cohomology at zero [CHARGED application of existing FREE theorems].** From P002 and (H), \(H_0(X_0)=\mathbb Z\) and \(H_1(X_0)=H_2(X_0)=H_3(X_0)=0\). Here first homology is the abelianization of the fundamental group. The singular chain group \(C_q(X_0;\mathbb Z)\) is the free abelian group on the continuous singular \(q\)-simplices, so the free-chain hypothesis of the integral cohomological universal coefficient theorem holds in every degree. The augmentation on zero-chains induces \(H_0(X_0;\mathbb Z)\cong\mathbb Z\): the boundary of a path identifies its endpoint classes, every pair of points is joined, and \(X_0\) is nonempty. More explicitly, choose a point \(x_0\); subtracting the augmentation times \([x_0]\) expresses every augmentation-zero zero-chain as a sum of endpoint differences, hence as a boundary. Conversely each boundary has augmentation zero, and \([x_0]\) maps to 1. No finite-generation assumption is needed. The vanishing of \(\operatorname{Ext}^1(\mathbb Z,\mathbb Z)\) follows because an extension of the free group \(\mathbb Z\) splits by lifting its generator; \(\operatorname{Ext}^1(0,\mathbb Z)\) and \(\operatorname{Hom}(0,\mathbb Z)\) vanish as well. Apply the integral cohomological universal coefficient sequence
\[
 0\to\operatorname{Ext}^1(H_{n-1}(X_0),\mathbb Z)
   \to H^n_{\mathrm{sing}}(X_0;\mathbb Z)
   \to\operatorname{Hom}(H_n(X_0),\mathbb Z)\to0.
\]
For \(n=1\), the left term is zero because \(H_0=\mathbb Z\) is free, and the right term is zero because \(H_1=0\). For \(n=2,3\), both adjacent homology groups are zero, so both end terms vanish. These standard facts are [Hatcher, Theorems 2A.1 and 3.2](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). 

**P013a — Topology and comparison with the total groups [CHARGED application of FREE comparison].** The native zero member is locally contractible: a sufficiently small ball in a coordinate chart gives a contractible neighborhood of each point. It is metrizable: its locally Euclidean Hausdorff topology is locally compact and regular, and the second-countable regular metrization theorem applies. The existing singular-to-constant-sheaf cohomology comparison therefore identifies these vanishings with the total groups of P011. Hence those total groups vanish in degrees 1–3. The comparison theorem, including these topological hypotheses, is an existing FREE input; it is not inferred merely from equality of abstract ranks.

**P014 — The remaining section hypothesis [CHARGED].** Assume
\[
                                E_2^{0,3}(0)\ne0.                              \tag{S}
\]
Equivalently the group has two distinct elements, or a nonzero element. Apply P012 to the actual zero-member sequence using P013 and (S). This proves \(T_0\). Therefore P009 with \(Q_\ell=T_\ell\) proves the entire raw circuit, and
\[
       (X_\ell\text{ simply connected}\ \land T_\ell)\quad\Longleftrightarrow\quad\ell=0. \tag{7}
\]
Hypothesis (S) is not proved unconditionally in this chapter. P018a–P018i give a conditional alternative supplier with the necessary local hypotheses spelled out. The old zero-framing integral coordinate on the degree-three section group implies it: pull back \(1\in\mathbb Z\) through that coordinate and through the literal-page comparison. Its image cannot be zero. Thus the old hypotheses imply (S), but three rank-one coordinates are stronger than the single nontriviality assertion now consumed. The expected inhabitant is the nonzero global section in degree three on the actual compactified base; a nonzero section on the regular locus alone does not prove its extension across the singular points. No cone-point or cusp specialization theorem is silently discharged.

**P015 — Compatibility with the existing normalized world [CHARGED].** Suppose for each framing one also supplies integral isomorphisms from the three source and three target groups to \(\mathbb Z\), and vanishing of the two middle groups \(E_2^{1,1},E_2^{1,2}\). The normalized lower page contains exactly the same groups and maps as P011 together with these extra data. Its transfer condition is, by definition, the first two literal maps bijective and the third nonzero. It is therefore exactly \(T_\ell\). Consequently (7) and the six arrows imply every existing normalized circuit statement without changing its conclusion. The stronger coordinate hypotheses remain admissible arguments to compatibility corollaries; they cease to be requirements for the raw circuit. Equivalently, if a family of normalized pages is retained as the main representation, its only additional circuit premise need be transfer on its zero page. A transfer-if-and-only-if-zero premise is unnecessary.

**P016 — Coordinates do not compute a prescribed scalar [FREE observation and CHARGED consequence].** Let \(d:A\to B\) be an isomorphism of abelian groups and let \(s:A\cong\mathbb Z\). Define \(t=s\circ d^{-1}\). Then for every integer \(n\),
\[
                         t(d(s^{-1}(n)))=n.
\]
Indeed \(d^{-1}d\) and \(ss^{-1}\) are identities. The transported target coordinates used by the existing zero-page construction have exactly this form, so their coefficients are \(+1\). They do not establish a coefficient \(p_0=-1\) in geometrically prescribed coordinates. The stronger marked transgression formulas remain the separate conditional conclusions of the forward-page textbook. P014 does not prove them. Neither is it a replacement proof of forward-page P045's derivation of total vanishing from those formulas: here total vanishing is obtained from the independent hypothesis (H). This distinction is essential if another proof seeks to establish (H).

**P017 — Endpoint conservation [CHARGED consequence].** Retain the sphere-recognition result of P006 and the atlas transport of [the accepted native analytic-center chapter, P030](CENTER_NATIVE_ANALYTIC_CENTER_TEXTBOOK.md), with its proof unchanged.
Under the existing endpoint hypotheses, the supplied native complex atlas and that homeomorphism satisfy the hypotheses of the retained transport theorem. Its conclusion is exactly the existing complex C¹ atlas on the unit six-sphere with its given topology. Thus every existing endpoint remains a corollary with its existing arguments.
The separate change identified as synthesis P02 factors the bare endpoint below all Leray-page hypotheses; that factorization is not reproduced here. This chapter proves no compatibility with a separately fixed real smooth sphere structure.

## Simpler mathematics

**P018 — The replacement and its size [CHARGED comparison of proofs].** The theorem replaced as a circuit prerequisite is “transfer by itself detects the zero framing.” P004–P009 replace its use by the surjective character and a proof of the auxiliary condition at zero. P011–P014 further replace the all-framing coordinate requirements by the literal maps and (S). No shorter valid argument found here eliminates (S) while retaining the nonzero-third-map assertion: injectivity of a map with zero source does not make it nonzero. The proof has no synthesis gap once (S) and (H) are left explicit. The old torsion-loop, Ext-obstruction and reverse degree-two-abutment chain comprises 24 source declarations in 375 physical lines at the inspected revision. The checked replacement and the small applications suggest 80–140 lines of implementation, or 235–295 fewer lines if that independent chain is removed. These are estimates, not an edited-tree measurement. Retaining its independent theorems yields a smaller circuit dependence but no such deletion.


**P018a — Extension of a multiple across finitely many points [FREE lemma].** Let \(B\) be a T₁ space, \(Z\subset B\) a finite set, \(U=B\setminus Z\), and \(j:U\hookrightarrow B\) the open inclusion. Let \(F\) be a sheaf of abelian groups on \(B\), let \(L\) be a sheaf on \(U\), and fix an isomorphism \(F|_U\cong L\). For an open \(V\subset B\), the direct image is \((j_*L)(V)=L(V\cap U)\). The unit \(u:F\to j_*L\) restricts sections and applies the chosen isomorphism. A stalk is the group of germs of sections over neighborhoods, with two representatives equal precisely when they agree on a smaller neighborhood. Write \(u_z:F_z\to(j_*L)_z\) for the induced map. Let \(s\in\Gamma(U,L)\) have infinite additive order, meaning \(ns\ne0\) for every positive integer \(n\). Regard \(s\) as a global section of \(j_*L\), with germ \(\bar s_z\). Suppose that, for each \(z\in Z\), there are a positive integer \(m_z\) and \(a_z\in F_z\) such that
\[
                         u_z(a_z)=m_z\bar s_z.                         \tag{L}
\]
Then there are a positive integer \(N\) and a section \(\sigma\in\Gamma(B,F)\) whose restriction, under the chosen isomorphism, is \(Ns\). In particular \(\sigma\ne0\). No injectivity of \(u_z\) is assumed.

**P018b — Proof of the extension lemma [FREE].** Take \(N=\prod_{z\in Z}m_z\), with empty product 1. Every factor is positive and divides \(N\). The germ \(b_z=(N/m_z)a_z\) maps to \(N\bar s_z\). Represent \(b_z\) by a section over a neighborhood \(V_z\). Equality of germs in \(j_*L\) permits shrinking \(V_z\) until the restriction of this section to \(V_z\cap U\), read in \(L\), is exactly \(Ns\) there. Remove the finitely many other points of \(Z\) from \(V_z\); the result is still open, still contains \(z\), and retains that equality after restriction. For distinct \(z,w\), the intersection \(V_z\cap V_w\) lies in \(U\). The two local sections agree there because their images in \(L\) agree and the identification \(F|_U\cong L\) is an isomorphism. They also agree with the section on \(U\) corresponding to \(Ns\). These opens cover \(B\), so the sheaf gluing axiom gives \(\sigma\). Its restriction is \(Ns\), which is nonzero since \(N>0\) and \(s\) has infinite order; therefore \(\sigma\) is nonzero. The empty-set case is the same argument with the single open \(U=B\). This proof uses neither uniqueness of a singular germ lift nor cohomology of a kernel sheaf.

**P018c — The regular section at zero [CHARGED existing input].** For this optional supplier fix \(\ell=0\), put \(F=R^3(f_0)_*\mathbb Z\), and let \(Z=\{z_0,z_1,z_2\}\) consist of the cusp and the two finite singular values. These points are distinct; their complement is the regular base \(U\). The base is a Hausdorff two-sphere, hence T₁. Use the established native isomorphism of \(F|_U\) with the regular local system \(L\). Its section group is isomorphic to \(\mathbb Z\). Pulling back 1 gives an infinite-order section \(s\): a relation \(ns=0\) would give \(n=0\) in \(\mathbb Z\). Under the established comparison with invariant fibre cohomology, this section is the class \(g=\gamma\smile u\smile w\) in \(H^3(T^4;\mathbb Z)\). Fix these actual comparisons, including the regular fibre trivializations. An isomorphism of abstract ranks alone is insufficient for the local steps below.

**P018d — The covering transfer used here [FREE existing theorem].** Let \(\pi:T\to S\) be a covering of positive finite degree \(m\), with every fibre of cardinality \(m\). Suppose a finite group \(G\), of order \(m\), acts continuously on \(T\), freely and transitively on each fibre, and \(\pi\) is its principal quotient covering. Integral cohomological transfer satisfies
\[
 \pi^*\operatorname{tr}(g)=\sum_{h\in G}h^*g
                  =m g\quad\text{if }h^*g=g\text{ for every }h\in G.       \tag{8}
\]
For completeness, sum all lifts of each singular simplex of \(S\) to define the chain transfer. A simplex has one lift for each choice in the fibre over a vertex; existence and uniqueness follow from covering-space lifting on a contractible simplex. Restricting to any face gives a bijection of the corresponding sets of lifts, so the sum commutes with boundaries. The lifts of \(\pi\circ t\), for a simplex \(t\) in \(T\), are exactly its \(G\)-translates. Thus chain transfer after projection is the sum of translations. Dualizing and passing to cohomology gives the first equality in (8). Invariance gives the second. This proves the direction used here; no assertion about torsion in \(H^3(S;\mathbb Z)\) is involved.

**P018e — The actual finite-point comparisons [CHARGED explicit local hypotheses].** At \(z_i\), \(i=1,2\), take \(m_1=3,m_2=4\), the native principal cover \(\pi_i:T^4\to S_i=T^4/C_{m_i}\), and its actual continuous cyclic action. Its positive degree, fibre cardinality and principal-cover properties are established native inputs. To apply (8), also use the comparison identifying this action on fibre cohomology with the local monodromy action. In particular every element fixes the class \(g\) of P018c. The remaining local comparisons are the isomorphisms and equations
\[
 \alpha_i:F_{z_i}\overset{\sim}{\longrightarrow}H^3(S_i;\mathbb Z),\qquad
 \beta_i:(j_*L)_{z_i}\overset{\sim}{\longrightarrow}
                     H^3(T^4;\mathbb Z)^{C_{m_i}},
\]
\[
 \iota_i\beta_i u_{z_i}=\pi_i^*\alpha_i,
       \qquad \iota_i\beta_i(\bar s_{z_i})=g,                    \tag{F}
\]
where \(\iota_i\) is the inclusion of invariants into fibre cohomology. These are equations for the actual restriction unit and the actual quotient pullback. They are stated as local hypotheses here, not inferred from the displayed group isomorphism types. The accepted finite-point specialization statements may supply them, but their construction is not repeated. Neither injectivity of \(u_{z_i}\) nor torsion-freeness of the quotient cohomology is a premise.

**P018f — The two finite local lifts [CHARGED consequences].** Define
\(a_i=\alpha_i^{-1}(\operatorname{tr}_i(g))\).
Equation (F) and (8) give
\[
 \iota_i\beta_i u_{z_i}(a_i)=m_i g
                  =\iota_i\beta_i(m_i\bar s_{z_i}).
\]
The composite \(\iota_i\beta_i\) is injective, so \(u_{z_i}(a_i)=m_i\bar s_{z_i}\). In particular the first finite point supplies a lift of \(3\bar s_{z_1}\), and the second supplies a lift of \(4\bar s_{z_2}\). The injectivity just used is that of the chosen identification of nearby germs with invariants, not injectivity of the singular stalk map.

**P018g — The cusp lift [CHARGED remaining hypothesis].** Require a positive integer \(m_0\) and \(a_0\in F_{z_0}\) such that
\[
                         u_{z_0}(a_0)=m_0\bar s_{z_0}.                  \tag{C}
\]
The stronger accepted cusp specialization statement in forward-page P006–P006a would give this with \(m_0=1\), after its actual-map comparison is supplied. This chapter neither proves that specialization nor asserts that it is already supplied unconditionally. A matrix right inverse, a degree-two specialization, or an isomorphism of abstract cohomology groups is not a proof of (C). A negative nonzero multiple, if obtained instead, can be made positive by negating both its coefficient and its chosen preimage.

**P018h — Global nontriviality and its page comparison [CHARGED consequence].** Under (F), the action comparisons in P018e, and (C), apply P018a–P018b with the lifts of P018f–P018g. It gives a section \(\sigma\ne0\) restricting to \(12m_0s\); if \(m_0=1\), this is \(12s\). For any sheaf, its degree-zero sheaf cohomology is its global-section group, by the degree-zero normalization of the right-derived global-sections functor. Use that natural identification for this \(F\), followed by the fixed literal Leray-page identification
\[
          E_2^{0,3}(0)\cong H^0(B,R^3(f_0)_*\mathbb Z)
                           \cong\Gamma(B,F).                         \tag{9}
\]
The inverse image of \(\sigma\) under (9) is nonzero because both maps are group isomorphisms. This proves (S) from the displayed local hypotheses, and hence the raw circuit from those hypotheses and (H) by P014. The degree-zero comparison and the literal-page comparison are distinct steps, and neither is replaced by a rank calculation.

**P018i — What this additional simplification replaces [CHARGED comparison of proofs].** Solely as a supplier of (S), P018a–P018h replace the need for all three exact source coordinates of forward-page P017–P017a and its node N10b. Only one regular section, its finite nonzero multiples, and the actual local comparison maps are required. Singular-stalk injectivity, exact finite-point image lattices, torsion-freeness of the finite quotients, degree-one and degree-two coordinates, and a primitive degree-three index calculation are unnecessary for this existence argument. They remain independent conclusions if wanted elsewhere. Relative to the conditional circuit P014 this adds a supplier; it does not delete a proof of (S), since none was asserted. The extension lemma and applications are estimated at 120–300 additional formal lines once the local comparison interfaces exist, excluding missing cusp geometry. No total saving is asserted for this addition. Its assumptions are stronger than simply assuming (S), but weaker in content than demanding the full marked coordinate theorem solely for this purpose. The main six-arrow proof and its 80–140-line estimate are unchanged.

**P019 — Accepted paragraphs and numbered nodes.** In the forward-page textbook, P046's transfer-only converse is retired as the proof required for W2→W3; the corresponding determinant/transfer node is N28. Its determinant assertion is retained, and its stronger transfer assertion may remain an independent consequence of the marked differential calculation. P046a and nodes N28a–N28b give a full marked fundamental-group identification; that stronger identification is not a prerequisite for (3). P017a/N10b, P045b/N29–N29a, and R001 retain their exact marked conclusions if the independent normalized-page theorem is wanted. Their role as mandatory coordinate suppliers to this circuit is replaced by P014–P015. No remaining paragraph or numbered node of that forward theorem is reproved here; in particular its local geometric assumptions remain in force. Its P043–P044 spectral reasoning and FL N26 are retained as existing FREE material, with the one-direction application in P012 requiring fewer hypotheses. FL N27, the unit-case vanishing application sourced to P043/P045, is CHARGED and is retained with its additional hypotheses; P012 is not a replacement proof of its converse direction.

**P020 — Comparison and the amended register.** Write FL for [the forward-page ledger](CENTER_NATIVE_FORWARD_PAGE_LEDGER.md) and CL for [the analytic-comparison ledger](CENTER_NATIVE_ANALYTIC_COMPARISON_LEDGER.md). No numbered FL or CL node directly assumes the transfer-only framing detector. FL's aggregate theorem inventory alone lists that detector and the nonzero-framing packaging at lines 236956 and 236959. The normalized family interface replaces
\[
                         \forall\ell\;(T_\ell\Longleftrightarrow\ell=0)
          \qquad\text{by the single assumption}\qquad T_0.              \tag{10}
\]
Its page data and definition of W2 are retained. The raw native theorem instead has the independent assumptions (H) and (S). Transfer alone implying W3 is no longer a consequence of this weakened interface. The concrete native detector and nonzero-framing obstruction are established theorems at the inspected revision, rather than outstanding mathematical assumptions; retaining them independently retains their own proofs. Only their required use by the circuit is retired.

**P020a — Exact forward-page conservation.** FL N10b retains its three coordinate outputs for the independent normalized theorem; only its degree-three coordinate is needed to imply (S). FL N29–N29a retain the marked packaging and signed differential equations. FL N28 retains its determinant formula and its stronger conditional assertion that all three evaluated differentials are bijective exactly at zero; this assertion is no longer the proof required for the circuit's fifth arrow. FL N28a–N28b retain their full marked fundamental-group conclusions independently. Every other numbered FL statement is unchanged. Thus these are retirements of mandatory circuit dependencies, not replacement proofs or deletions of the stronger numbered statements. Forward-page P017a, P045b, P046–P046a and R001 retain their labels and their independent marked mathematical meanings.

**P020b — Exact comparison conservation.** All CL nodes N001–N350 retain their statements. N344–N350 supply, respectively, the open-center map, its open-embedding proof, the cap map, its open-embedding proof, the overlap equation, coverage, and exact intersection. CL §4.1's endpoint consumer retains its conditional statement. Comparison P045b–P045d and P047–P050, together with all preceding comparison paragraphs, are unchanged. These comparison outputs are not inputs to the native proof here.

**P020c — Hypotheses and independent conclusions.** The primary circuit register contains (H) and (S); simple connectivity, framing uniqueness, convergence and support remain established results, and top homology remains derived. For the optional supplier, (S) may instead be proved using the explicit actual-action and finite-point comparisons (F) and the cusp lift (C), with the regular-section and finite-cover inputs in P018c–P018e. No local hypothesis is thereby discharged without its proof. A native complex atlas is required only for the atlas endpoint. The optional normalized register retains its old coordinate data. A separate transfer-only theorem, if retained, keeps its own middle-group and torsion hypotheses. These assertions must not be merged into a claim that (7) proves transfer alone detects framing.
